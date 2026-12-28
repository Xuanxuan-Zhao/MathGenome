import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HRatCriterion
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C5_13
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HBChange
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C5_10
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C5_6
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HLocalData
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.SingularChains
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.PrismHomotopy
noncomputable section
open CategoryTheory HomologicalComplex P202.Cellular P202Specs.Topology Function
open P202Specs.CupProduct
universe u
namespace JointTopology.Homotopy.HRatCriterion
open PL Layers Compare DeRham SimpCochain HLocalData.Spec
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
section Grading
open DirectSum
variable {A B : CDGA.{u}}
private abbrev part (A : CDGA.{u}) := GradedAlgebra.proj A.grade

private lemma same {n} {a : A} (ha : a ∈ A.grade n) : part A n a = a :=
  decompose_of_mem_same _ ha

private lemma other {i n} {a : A} (ha : a ∈ A.grade i) (h : i ≠ n) :
    part A n a = 0 := decompose_of_mem_ne _ ha h

private lemma diff (A : CDGA.{u}) (n) (a : A) :
    part A (n+1) (A.d a) = A.d (part A n a) := by
  induction a using Decomposition.inductionOn A.grade with
  | zero => simp
  | add a b ha hb => rw [map_add,map_add,map_add,ha,hb,map_add]
  | @homogeneous i a =>
    by_cases h : i = n
    · subst i
      rw [same (A.degree a.property),same a.property]
    rw [other (A.degree a.property) (by omega),other a.property h,map_zero]

private lemma diffZero (A : CDGA.{u}) (a : A) : part A 0 (A.d a) = 0 := by
  induction a using Decomposition.inductionOn A.grade with
  | zero => simp
  | add a b ha hb => rw [map_add,map_add,ha,hb,add_zero]
  | @homogeneous i a => exact other (A.degree a.property) (by omega)

private lemma partMap (f : CDGA.Hom A B) (n) (a : A) :
    part B n (f.toAlgHom a) = f.toAlgHom (part A n a) := by
  induction a using Decomposition.inductionOn A.grade with
  | zero => simp
  | add a b ha hb => rw [map_add,map_add,map_add,ha,hb,map_add]
  | @homogeneous i a =>
    by_cases h : i = n
    · subst i
      rw [same (f.graded a.property),same a.property]
    rw [other (f.graded a.property) h,other a.property h,map_zero]

private def Test (f : CDGA.Hom A B) (n : ℕ) : Prop :=
  (∀ a : A.grade n, A.d a = 0 → f.toAlgHom a ∈ LinearMap.range B.d →
    a.val ∈ LinearMap.range A.d) ∧
  ∀ b : B.grade n, B.d b = 0 → ∃ a : A.grade n, A.d a = 0 ∧
    f.toAlgHom a - b.val ∈ LinearMap.range B.d

/-- Project primitives and closed representatives to the required degree.
Conversely, sum the finitely many homogeneous lifts of a cycle. -/
private lemma gradedTest (f : CDGA.Hom A B) :
    f.IsQuasiIso ↔ ∀ n, Test f n := by
  classical
  constructor
  · intro h n
    constructor
    · intro a ha he
      let c : A.cycles := ⟨a,ha⟩
      change c ∈ A.boundaries
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      apply h.1
      rw [map_zero]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (show f.onCycles c ∈ B.boundaries from he)
    · intro b hb
      let c : B.cycles := ⟨b,hb⟩
      obtain ⟨x,hx⟩ := h.2 (Ideal.Quotient.mk B.boundaries c)
      obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
      change Ideal.Quotient.mk B.boundaries (f.onCycles a) = _ at hx
      obtain ⟨z,hz⟩ := Ideal.Quotient.eq.mp hx
      change B.d z = f.toAlgHom a.val - b.val at hz
      refine ⟨decompose A.grade a.val n, ?_, ?_⟩
      · change A.d (part A n a.val) = 0
        rw [← diff,show A.d a.val = 0 from a.property,map_zero]
      change f.toAlgHom (part A n a.val) - b.val ∈ _
      have e := congrArg (part B n) hz
      rw [map_sub,partMap,same b.property] at e
      rw [← e]
      cases n with
      | zero => rw [diffZero]; exact Submodule.zero_mem _
      | succ n => rw [diff]; exact LinearMap.mem_range_self _ _
  · intro h
    constructor
    · apply (injective_iff_map_eq_zero f.onCohomology).mpr
      intro x hx
      obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
      change Ideal.Quotient.mk B.boundaries (f.onCycles a) = 0 at hx
      obtain ⟨z,hz⟩ := Ideal.Quotient.eq_zero_iff_mem.mp hx
      change B.d z = f.toAlgHom a.val at hz
      apply Ideal.Quotient.eq_zero_iff_mem.mpr
      change a.val ∈ LinearMap.range A.d
      rw [← sum_support_decompose A.grade a.val]
      apply Submodule.sum_mem
      intro n _
      apply (h n).1 (decompose A.grade a.val n)
      · change A.d (part A n a.val) = 0
        rw [← diff,show A.d a.val = 0 from a.property,map_zero]
      change f.toAlgHom (part A n a.val) ∈ _
      rw [← partMap,← hz]
      cases n with
      | zero => rw [diffZero]; exact Submodule.zero_mem _
      | succ n => rw [diff]; exact LinearMap.mem_range_self _ _
    · intro x
      obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective x
      have lift (n : ℕ) : ∃ a : A.grade n, A.d a = 0 ∧
          f.toAlgHom a - part B n b.val ∈ LinearMap.range B.d := by
        apply (h n).2 (decompose B.grade b.val n)
        change B.d (part B n b.val) = 0
        rw [← diff,show B.d b.val = 0 from b.property,map_zero]
      choose a ha he using lift
      let s := (decompose B.grade b.val).support
      let c : A.cycles := ⟨∑ n ∈ s, (a n).val, by
        change A.d _ = 0
        rw [map_sum]; exact Finset.sum_eq_zero fun n _ => ha n⟩
      refine ⟨Ideal.Quotient.mk A.boundaries c, ?_⟩
      change Ideal.Quotient.mk B.boundaries (f.onCycles c) = _
      apply Ideal.Quotient.eq.mpr
      change f.toAlgHom (∑ n ∈ s, (a n).val) - b.val ∈ LinearMap.range B.d
      have eb : ∑ n ∈ s, part B n b.val = b.val := sum_support_decompose B.grade _
      rw [map_sum,← eb,← Finset.sum_sub_distrib]
      exact Submodule.sum_mem _ fun n _ => he n
end Grading

section Duality
private abbrev K (T : TopCat.{u}) := P202Specs.SingularChains.complex ℚ ℚ T
private abbrev D (T : TopCat.{u}) (n : ℕ) := Module.Dual ℚ ((K T).homology n)
variable {T U : TopCat.{u}} {n : ℕ}

/-- Evaluation on cycles is the given functional on homology. -/
private def Rep (c : Cochain ℚ T n) (p : D T n) : Prop :=
  ∀ z : (K T).cycles n, c ((K T).iCycles n z) = p ((K T).homologyπ n z)

private lemma uniqueRep {p q : D T n} {c : Cochain ℚ T n}
    (hp : Rep c p) (hq : Rep c q) : p = q := by
  ext x
  obtain ⟨z,rfl⟩ := (ModuleCat.epi_iff_surjective ((K T).homologyπ n)).mp inferInstance x
  exact (hp z).symm.trans (hq z)

private lemma existsRep (c : Cochain ℚ T n) (hc : delta ℚ T n c = 0) :
    ∃ p, Rep c p := by
  let L := K T
  have h : c.comp (L.iCycles n).hom ∈ LinearMap.range (L.homologyπ n).hom.dualMap := by
    rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker,Submodule.mem_dualAnnihilator]
    intro z hz
    let S := ShortComplex.mk _ _ (L.toCycles_comp_homologyπ (n+1) n)
    have he := S.exact_of_g_is_cokernel
      (L.homologyIsCokernel (n+1) n ((ComplexShape.down ℕ).prev_eq' rfl))
    obtain ⟨x,hx⟩ := (S.moduleCat_exact_iff.mp he) z hz
    change L.toCycles (n+1) n x = z at hx
    change c (L.iCycles n z) = 0
    rw [← hx,← ModuleCat.comp_apply,toCycles_i]
    exact LinearMap.congr_fun hc x
  obtain ⟨p,hp⟩ := h
  exact ⟨p,fun z => (LinearMap.congr_fun hp z).symm⟩

private lemma realizeRep (p : D T n) :
    ∃ c : Cochain ℚ T n, delta ℚ T n c = 0 ∧ Rep c p := by
  let L := K T
  obtain ⟨c,hc⟩ := LinearMap.dualMap_surjective_of_injective
    (f := (L.iCycles n).hom) ((ModuleCat.mono_iff_injective _).mp inferInstance)
    (p.comp (L.homologyπ n).hom)
  have hr : Rep (T := T) (n := n) c p := fun z => LinearMap.congr_fun hc z
  refine ⟨c,?_,hr⟩
  apply LinearMap.ext
  intro x
  change c (L.d (n+1) n x) = 0
  rw [← L.toCycles_i (n+1) n,ModuleCat.comp_apply]
  refine (hr _).trans ?_
  rw [← ModuleCat.comp_apply,
    toCycles_comp_homologyπ]
  exact map_zero p

private lemma zeroRep (c : Cochain ℚ T 0) : Rep c 0 ↔ c = 0 := by
  constructor
  · intro h
    apply LinearMap.ext
    intro x
    have e := (ComplexShape.down ℕ).next_eq_self' 0 (fun k => Nat.succ_ne_zero k)
    have hx : (K T).d 0 0 x = 0 := by rw [(K T).shape _ _ (Nat.succ_ne_zero 0)]; rfl
    have he := h ((K T).cyclesMk x 0 e hx)
    exact (congrArg c ((K T).i_cyclesMk x 0 e hx).symm).trans he
  · rintro rfl z
    rfl

private lemma succRep (c : Cochain ℚ T (n+1)) :
    Rep c 0 ↔ ∃ b, delta ℚ T n b = c := by
  change Rep c 0 ↔ c ∈ LinearMap.range ((K T).d (n+1) n).hom.dualMap
  rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker,Submodule.mem_dualAnnihilator]
  constructor
  · intro h x hx
    have he := h ((K T).cyclesMk x n ((ComplexShape.down ℕ).next_eq' rfl) hx)
    exact (congrArg c ((K T).i_cyclesMk x n ((ComplexShape.down ℕ).next_eq' rfl) hx).symm).trans he
  · intro h z
    apply h
    change (K T).d (n+1) n ((K T).iCycles (n+1) z) = 0
    rw [← ModuleCat.comp_apply,iCycles_d]; rfl

private lemma evalD (c : Cochain ℚ T n) :
    evalSingular T (n+1) (delta ℚ T n c) =
      δc (absSub (TopCat.toSSet.obj T)) n (evalSingular T n c) := by
  obtain ⟨E,hE,hd,_⟩ := singular T
  have e : E = evalSingular T := by
    funext m
    apply LinearEquiv.ext
    intro a
    exact Subtype.ext (funext (hE m a))
  subst E
  exact hd n c

variable {S : SimplexSystem} {P : PolynomialForms.{u} S}
private abbrev sing (T : TopCat.{u}) := TopCat.toSSet.obj T
private structure Comparison (P : PolynomialForms.{u} S) where
  F : Transform P
  chain : ∀ n X a, (F (n+1) X (df P n X a)).val = δc (absSub X) n (F n X a).val
  nat : ∀ {X Y} (i : X ⟶ Y) n a, F n X (fp P n i a) = cp n i (F n Y a)
  iso : ∀ X, ClassIso P F (absSub X)

variable (G : Comparison P)
private def integrate (T : TopCat.{u}) (n : ℕ) :
    (space P T).grade n →ₗ[ℚ] Cochain ℚ T n :=
  (evalSingular T n).symm.toLinearMap.comp
    ((normalized n (sing T)).subtype.comp (G.F n (sing T)))

private lemma ev (a : (space P T).grade n) :
    evalSingular T n (integrate G T n a) = (G.F n (sing T) a).val :=
  (evalSingular T n).apply_symm_apply _

private lemma intD (a : (space P T).grade n) :
    integrate G T (n+1) (df P n (sing T) a) = delta ℚ T n (integrate G T n a) := by
  apply (evalSingular T _).injective
  rw [ev,evalD,ev,G.chain]

private lemma closed (a : (space P T).grade n) (ha : (space P T).d a = 0) :
    ∃ p, Rep (integrate G T n a) p := by
  apply existsRep
  rw [← intD,show df P n (sing T) a = 0 from Subtype.ext ha,map_zero]

private lemma exactRep (a : (space P T).grade n) (ha : (space P T).d a = 0) :
    Rep (integrate G T n a) 0 ↔ a.val ∈ LinearMap.range (space P T).d := by
  have hd : df P n (sing T) a = 0 := Subtype.ext ha
  have iso := G.iso (sing T)
  constructor
  · intro h
    cases n with
    | zero =>
      have e := (zeroRep _).mp h
      have hv := ev G a
      rw [e,map_zero] at hv
      have hz := iso.1 a (restrictEmpty P _ a) hd (congrArg Subtype.val hv.symm)
      exact ⟨0, (map_zero _).trans (congrArg Subtype.val hz.symm)⟩
    | succ n =>
      obtain ⟨b,hb⟩ := (succRep _).mp h
      have e := congrArg (evalSingular T (n+1)) hb
      rw [ev,evalD] at e
      obtain ⟨z,_,hz⟩ := iso.2.2.1 n a (restrictEmpty P _ a) hd
        (evalSingular T n b) (congrArg Subtype.val e.symm)
      exact ⟨z.val,congrArg Subtype.val hz⟩
  · rintro ⟨z,hz⟩
    have e := congrArg (part (space P T) n) hz
    rw [same a.property] at e
    cases n with
    | zero =>
      rw [diffZero] at e
      rw [zeroRep,show a = 0 from Subtype.ext e.symm,map_zero]
    | succ n =>
      rw [diff] at e
      let b := DirectSum.decompose (space P T).grade z n
      have he : df P n (sing T) b = a := Subtype.ext e
      exact (succRep _).mpr ⟨integrate G T n b,by rw [← intD,he]⟩

private lemma liftRep (p : D T n) :
    ∃ a : (space P T).grade n, (space P T).d a = 0 ∧ Rep (integrate G T n a) p := by
  obtain ⟨c,hc,hr⟩ := realizeRep p
  have hd := evalD c
  rw [hc,map_zero] at hd
  have iso := G.iso (sing T)
  cases n with
  | zero =>
    obtain ⟨a,_,ha,he⟩ := iso.2.1 (evalSingular T 0 c) hd.symm
    have eq : integrate G T 0 a = c := by
      apply (evalSingular T 0).injective
      rw [ev]
      exact Subtype.ext he
    exact ⟨a,congrArg Subtype.val ha,eq.symm ▸ hr⟩
  | succ n =>
    obtain ⟨a,b,_,ha,he⟩ := iso.2.2.2 n (evalSingular T (n+1) c) hd.symm
    have hz : Rep (integrate G T (n+1) a - c) 0 := by
      apply (succRep _).mpr
      refine ⟨(evalSingular T n).symm b,?_⟩
      apply (evalSingular T _).injective
      rw [evalD,LinearEquiv.apply_symm_apply,map_sub,ev]
      exact Subtype.ext he.symm
    refine ⟨a,congrArg Subtype.val ha,fun z => ?_⟩
    exact (sub_eq_zero.mp (hz z)).trans (hr z)

private abbrev H (f : T ⟶ U) (n : ℕ) :=
  (homologyMap (P202Specs.SingularChains.chainMap ℚ ℚ f) n).hom

private lemma pullRep (f : T ⟶ U) (a : (space P U).grade n) {p : D U n}
    (h : Rep (integrate G U n a) p) :
    Rep (integrate G T n (fp P n (TopCat.toSSet.map f) a)) ((H f n).dualMap p) := by
  have e : integrate G T n (fp P n (TopCat.toSSet.map f) a) =
      pullback ℚ f n (integrate G U n a) := by
    apply (evalSingular T _).injective
    apply Subtype.ext
    rw [ev,evalSingular_pull,ev,G.nat]
    rfl
  rw [e]
  intro z
  let F := P202Specs.SingularChains.chainMap ℚ ℚ f
  have eq := h (cyclesMap F n z)
  rw [← ModuleCat.comp_apply,cyclesMap_i,
      ← ModuleCat.comp_apply,← homologyπ_naturality] at eq
  exact eq

/-- Naturality identifies the two tests on classes with injectivity and
surjectivity of the algebraic dual of the homology map. -/
private lemma testDual (f : T ⟶ U) (n : ℕ) (G : Comparison P) :
    Test (spacePull P f) n ↔ Bijective (H f n).dualMap := by
  let l := fp P n (TopCat.toSSet.map f)
  have dl (a : (space P U).grade n) (ha : (space P U).d a = 0) :
      (space P T).d (l a) = 0 := by
    change (space P T).d ((spacePull P f).toAlgHom a) = 0
    rw [← (spacePull P f).chain,ha,map_zero]
  have sub (a : (space P U).grade n) (b : (space P T).grade n)
      {p : D U n} {q : D T n} (ha : (space P U).d a = 0) (hb : (space P T).d b = 0)
      (hp : Rep (integrate G U n a) p) (hq : Rep (integrate G T n b) q) :
      (l a).val - b.val ∈ LinearMap.range (space P T).d ↔ (H f n).dualMap p = q := by
    have hd : (space P T).d (l a - b).val = 0 := by
      change (space P T).d ((l a).val - b.val) = 0
      rw [map_sub,dl a ha,hb,sub_self]
    have hr : Rep (integrate G T n (l a - b)) ((H f n).dualMap p - q) := by
      rw [map_sub]
      intro z
      exact congrArg₂ (· - ·) (pullRep G f a hp z) (hq z)
    refine (exactRep G (l a - b) hd).symm.trans ?_
    rw [← sub_eq_zero]
    exact ⟨fun h => uniqueRep hr h,fun e => e ▸ hr⟩
  constructor
  · intro h
    constructor
    · apply (injective_iff_map_eq_zero _).mpr
      intro p hp
      obtain ⟨a,ha,hr⟩ := liftRep G p
      have he := pullRep G f a hr
      rw [hp] at he
      exact uniqueRep hr ((exactRep G a ha).mpr
        (h.1 a ha ((exactRep G (l a) (dl a ha)).mp he)))
    · intro q
      obtain ⟨b,hb,hq⟩ := liftRep G q
      obtain ⟨a,ha,he⟩ := h.2 b hb
      obtain ⟨p,hp⟩ := closed G a ha
      exact ⟨p,(sub a b ha hb hp hq).mp he⟩
  · intro h
    constructor
    · intro a ha he
      obtain ⟨p,hp⟩ := closed G a ha
      have hz := uniqueRep (pullRep G f a hp) ((exactRep G (l a) (dl a ha)).mpr he)
      have ep := h.1 (hz.trans (map_zero _).symm)
      exact (exactRep G a ha).mp (ep ▸ hp)
    · intro b hb
      obtain ⟨q,hq⟩ := closed G b hb
      obtain ⟨p,ep⟩ := h.2 q
      obtain ⟨a,ha,hp⟩ := liftRep G p
      exact ⟨a,ha,(sub a b ha hb hp hq).mpr ep⟩

theorem formsHomology (P : PolynomialForms.{u} S) (f : T ⟶ U) :
    (spacePull P f).IsQuasiIso ↔
    ∀ n, IsIso (homologyMap (P202Specs.SingularChains.chainMap ℚ ℚ f) n) := by
  obtain ⟨⟨I,hI⟩,h⟩ := comparisonTheorem P
  obtain ⟨F,_,_,ch,nat,_,_,_,_,iso⟩ := h I hI
  let G : Comparison P := ⟨F,ch,nat,fun X => (iso X _).1⟩
  rw [gradedTest]
  apply forall_congr'
  intro n
  rw [testDual f n G,LinearMap.dualMap_bijective_iff,ConcreteCategory.isIso_iff_bijective]
end Duality

section Scalars
open P202Specs.SingularChains
variable (B : Type) [CommRing B] [Module B ℚ]
private abbrev forgetB := ModuleCat.restrictScalars.{u,0,0} (Int.castRingHom B)

/-- The underlying integral complex of rational chains is independent of
the scalar ring used to form the free sums. -/
private def identify (T : TopCat.{u}) :
    ((forgetB B).mapHomologicalComplex _).obj (P202Specs.SingularChains.complex B ℚ T) ≅
      P202Specs.SingularChains.complex ℤ ℚ T := by
  let e (n : ℕ) : (((forgetB B).mapHomologicalComplex _).obj
      (P202Specs.SingularChains.complex B ℚ T)).X n ≃+
      (P202Specs.SingularChains.complex ℤ ℚ T).X n :=
    { toFun := fun x => x
      invFun := fun x => x
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl }
  refine HomologicalComplex.Hom.isoOfComponents (fun n => (e n).toIntLinearEquiv.toModuleIso) ?_
  intro i j h
  obtain rfl : j+1 = i := h
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  change Simplex T (j+1) →₀ ℚ at a
  change boundary ℤ ℚ T j a = boundary B ℚ T j a
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add,map_add,ha,hb]
  | single s b => rw [P202.SingularChains.boundary_single,P202.SingularChains.boundary_single]

private lemma base {T U : TopCat.{u}} (f : T ⟶ U) :
    QuasiIso (chainMap B ℚ f) ↔ QuasiIso (chainMap ℤ ℚ f) := by
  let g := ((forgetB B).mapHomologicalComplex _).map (chainMap B ℚ f)
  have e : g ≫ (identify B U).hom = (identify B T).hom ≫ chainMap ℤ ℚ f :=
    HomologicalComplex.Hom.ext (funext fun _ => ModuleCat.hom_ext (LinearMap.ext fun _ => rfl))
  rw [← quasiIso_map_iff_of_preservesHomology _ (forgetB B)]
  change QuasiIso g ↔ _
  rw [← quasiIso_iff_comp_right g (identify B U).hom,e,quasiIso_iff_comp_left]

private lemma extended {T U : TopCat.{u}} (f : T ⟶ U) :
    (∀ n, IsIso ((P202Specs.SingularChains.homologyFunctor B ℚ n).map f)) ↔
      QuasiIso (chainMap B ℚ f) := by
  rw [← quasiIso_extendMap_iff _ (degreeEmbedding 0),quasiIso_iff]
  exact forall_congr' fun n => (quasiIsoAt_iff_isIso_homologyMap _ n).symm

end Scalars


open C5_1.Spec
section Topology
variable {X Y U V : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace U] [TopologicalSpace V]
    [CWStructure X] [CWStructure Y] [CWStructure U] [CWStructure V]
    {x : X} {y : Y} {a : U} {b : V}

private abbrev HQ (n : ℤ) := P202Specs.SingularChains.homologyFunctor.{0,0,u} ℚ ℚ n

private lemma equivHom (f : PointedMap X Y x y) (g : PointedMap Y X y x)
    (h : (g.map.comp f.map).HomotopicRel (ContinuousMap.id X) {x})
    (k : (f.map.comp g.map).HomotopicRel (ContinuousMap.id Y) {y}) :
    homologyEquivalence ℚ f := by
  obtain ⟨h⟩ := h
  obtain ⟨k⟩ := k
  exact fun n => (P202.PrismHomotopy.homologyIso ℚ ℚ (TopCat.ofHom f.map)
    (TopCat.ofHom g.map) h.toHomotopy k.toHomotopy n).1

private lemma square (i : PointedMap X U x a) (j : PointedMap Y V y b)
    (f : PointedMap X Y x y) (g : PointedMap U V a b)
    (hi : homologyEquivalence ℚ i) (hj : homologyEquivalence ℚ j)
    (h : (g.map.comp i.map).HomotopicRel (j.map.comp f.map) {x}) :
    homologyEquivalence ℚ g ↔ homologyEquivalence ℚ f := by
  obtain ⟨h⟩ := h
  have ht : TopCat.Homotopy (TopCat.ofHom i.map ≫ TopCat.ofHom g.map)
      (TopCat.ofHom f.map ≫ TopCat.ofHom j.map) := h.toHomotopy
  apply forall_congr'
  intro n
  have e := (P202.PrismHomotopy.homology ℚ ℚ ht n).1
  change (HQ n).map (_ ≫ _) = (HQ n).map (_ ≫ _) at e
  rw [Functor.map_comp,Functor.map_comp] at e
  have ii : IsIso ((HQ n).map (TopCat.ofHom i.map)) := hi n
  have jj : IsIso ((HQ n).map (TopCat.ofHom j.map)) := hj n
  change IsIso ((HQ n).map (TopCat.ofHom g.map)) ↔ IsIso ((HQ n).map (TopCat.ofHom f.map))
  constructor
  · intro hg
    have : IsIso ((HQ n).map (TopCat.ofHom f.map) ≫ (HQ n).map (TopCat.ofHom j.map)) := by
      rw [← e]; infer_instance
    exact IsIso.of_isIso_comp_right _ ((HQ n).map (TopCat.ofHom j.map))
  · intro hf
    have : IsIso ((HQ n).map (TopCat.ofHom i.map) ≫ (HQ n).map (TopCat.ofHom g.map)) := by
      rw [e]; infer_instance
    exact IsIso.of_isIso_comp_left ((HQ n).map (TopCat.ofHom i.map)) _

/-- Transfer homology invariance from the constructed localization to
every universal rationalization by uniqueness under the source. -/
private lemma unitHom [SimplyConnectedSpace X]
    (x : ↥(skeleton X 0)) (a : ↥(skeleton U 0)) (i : PointedMap X U x.val a.val)
    (ha : rLocal Set.univ a) (hi : C5_6.Spec.universal Set.univ i) :
    homologyEquivalence ℚ i := by
  obtain ⟨W,t,c,w,k,hw,hk,_,hu⟩ := C5_6.localization Set.univ x
  let R := localRing Set.univ
  let : IsLocalization (denominators Set.univ) ℚ := HLocalData.rational
  let e := IsLocalization.algEquiv (denominators Set.univ) R ℚ
  let : Module R ℚ := Module.compHom ℚ e.toRingEquiv.toRingHom
  have hk' : homologyEquivalence ℚ k := by
    apply (extended ℚ (TopCat.ofHom k.map)).mpr
    rw [base ℚ,← base R,← extended]
    exact fun n => ((HBChange.comparison R (TopCat.ofHom k.map) hk).2 ℚ n).2
  obtain ⟨g,h,hg,_,hl,hr⟩ := C5_6.uniqueness Set.univ x w a k i hw ha hu hi
  let G : PointedMap W U w.val a.val := ⟨g.val,g.property⟩
  let H : PointedMap U W a.val w.val := ⟨h.val,h.property⟩
  let idU : PointedMap U U a.val a.val := ⟨ContinuousMap.id U,rfl⟩
  have hid : homologyEquivalence ℚ idU := fun n => by
    change IsIso ((HQ n).map (𝟙 (TopCat.of U)))
    infer_instance
  exact (square k idU i G hk' hid hg).mp (equivHom G H hl hr)
end Topology

theorem criterion : Spec.criterion.{u} := by
  intro S P X Y U V _ _ _ _ _ _ _ _ _ _ x y a b i j ha hb hi hj f
  constructor
  · obtain ⟨q,hq⟩ := (hi b hb).2 (Quotient.mk (HCG.Spec.basedSetoid x.val b.val)
      ⟨j.map.comp f.map,(congrArg j.map f.point).trans j.point⟩)
    obtain ⟨g,rfl⟩ := Quotient.exists_rep q
    exact ⟨⟨g.val,g.property⟩,Quotient.exact hq⟩
  intro g h
  have hf : (spacePull P (TopCat.ofHom f.map)).IsQuasiIso ↔ homologyEquivalence ℚ f := by
    rw [formsHomology]
    refine Iff.trans ?_ (extended ℚ (TopCat.ofHom f.map)).symm
    rw [quasiIso_iff]
    exact forall_congr' fun n => (quasiIsoAt_iff_isIso_homologyMap _ n).symm
  rw [hf,← square i j f g (unitHom x a i ha hi) (unitHom y b j hb hj) h]
  exact ⟨fun ⟨k,l,r⟩ => equivHom g k l r,C5_10.rationalWhitehead a b ha hb g⟩

end JointTopology.Homotopy.HRatCriterion
