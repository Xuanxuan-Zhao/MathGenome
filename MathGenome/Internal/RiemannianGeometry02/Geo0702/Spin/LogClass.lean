import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Spin.LogClass
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.LineBundles
import Mathlib.Topology.EMetricSpace.Paracompact
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.HomotopyTransport
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.CoverComparison
import Batteries.Tactic.OpenPrivate

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1000000

noncomputable section

open CategoryTheory HomologicalComplex ComplexShape
open P202Specs.SmallChainHomology
open Geo0702.CoverComplex.Spec Geo0702.Augmentation.Spec Geo0702.CoverComparison.Spec
open Specs.Geo0702.Spin.Lines Specs.Geo0702.Spin.UnitCircle Specs.Geo0702.Core.Principal
open Geo0702.Spin.UnitCircle
open scoped Manifold ContDiff

namespace Geo0702.LogClass

open Spec
private theorem unitExp_surjective' : Function.Surjective unitExpValue := by
  intro z
  obtain ⟨r, rfl⟩ := Circle.exp_surjective z
  refine ⟨r / (2 * Real.pi), ?_⟩
  rw [unitExpValue, mul_div_cancel₀ _ (by positivity : 2 * Real.pi ≠ 0)]

universe u v w
variable {X Y : TopCat.{w}} {ι κ : Type v} [LinearOrder ι] [LinearOrder κ]
  {U : OpenCover X ι}

private lemma exp_zero : unitExpValue 0 = 1 := by simp [unitExpValue]

private lemma exp_neg (r : ℝ) : unitExpValue (-r) = (unitExpValue r)⁻¹ := by
  simpa [unitExpValue, Circle.exp_neg] using
    congrArg Circle.exp (mul_neg (2 * Real.pi) r)

private lemma exp_sub (r s : ℝ) :
    unitExpValue (r - s) = unitExpValue r / unitExpValue s := by
  rw [sub_eq_add_neg, unitExp_add, exp_neg, div_eq_mul_inv]

private lemma inverse_transition (T : Presentation U) (i j : ι) (x : X)
    (hi : x ∈ U.sets i) (hj : x ∈ U.sets j) :
    T.val.g j i x = (T.val.g i j x)⁻¹ := by
  rw [← T.property] at hi hj
  apply eq_inv_of_mul_eq_one_left
  rw [T.val.comp j i j x hj hi hj, T.val.self j x hj]

private lemma liftOn [LocallyPathConnectedSpace X] {A : Set X} (hA : IsOpen A)
    (hcontract : A.Nonempty → ContractibleSpace A) (g : X → Circle)
    (hg : ContinuousOn g A) :
    ∃ f : X → ℝ, ContinuousOn f A ∧ ∀ x ∈ A, unitExpValue (f x) = g x := by
  classical
  by_cases h : A.Nonempty
  · letI := hcontract h
    letI := hA.locallyPathConnectedSpace
    let x₀ : A := ⟨h.choose, h.choose_spec⟩
    obtain ⟨r, hr⟩ := unitExp_surjective' (g x₀)
    let gA : C(A, Circle) := ⟨_, continuousOn_iff_continuous_domRestrict.mp hg⟩
    obtain ⟨f, ⟨_, hf⟩, _⟩ := unitExp_covering.existsUnique_continuousMap_lifts gA x₀ r hr
    let ft : X → ℝ := fun x => if hx : x ∈ A then f ⟨x, hx⟩ else 0
    have hft (x : A) : ft x = f x := dite_eq_left x.property
    refine ⟨ft, continuousOn_iff_continuous_domRestrict.mpr (f.continuous.congr fun x => (hft x).symm), ?_⟩
    intro x hx
    rw [hft (⟨x,hx⟩ : A)]
    exact congrFun hf ⟨x,hx⟩
  · rw [Set.not_nonempty_iff_eq_empty] at h
    subst A
    exact ⟨0, continuousOn_empty _, by simp⟩

private def orderedPair (i j : ι) (h : i < j) : Tuple ι 1 :=
  OrderEmbedding.ofStrictMono (fun k : Fin 2 => if k = 0 then i else j) (by
    intro a b hab
    fin_cases a <;> fin_cases b <;> first | exact h | contradiction | omega)

private lemma pair_intersection (i j : ι) (h : i < j) :
    intersection (P := AbsolutePair X) U (orderedPair i j h) = U.sets i ∩ U.sets j := by
  ext x
  simp only [intersection, Set.mem_iInter, Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
  rfl

theorem logarithms : logarithmsType.{v,w} := by
  intro X _ ι _ U hU T
  classical
  have existsLift (i j : ι) (h : i < j) :
      ∃ f : X → ℝ, ContinuousOn f (U.sets i ∩ U.sets j) ∧
        ∀ x ∈ U.sets i ∩ U.sets j, unitExpValue (f x) = T.val.g i j x := by
    apply liftOn ((U.isOpen i).inter (U.isOpen j))
    · rw [← pair_intersection i j h]
      exact hU 1 (orderedPair i j h)
    · simpa only [T.property] using T.val.continuousOn_g i j
  let t (i j : ι) (h : i < j) := (existsLift i j h).choose
  let f (i j : ι) : X → ℝ :=
    if h : i < j then t i j h else if h : j < i then fun x => -t j i h x else 0
  have hf_lt (i j : ι) (h : i < j) : f i j = t i j h := dite_eq_left h
  have hf_gt (i j : ι) (h : j < i) : f i j = fun x => -t j i h x := by
    simp [f, not_lt_of_gt h, h]
  have hf_eq (i : ι) : f i i = 0 := by simp [f]
  refine ⟨⟨f, ?_, ?_, fun i x => congrFun (hf_eq i) x, ?_⟩⟩
  · intro i j
    rcases lt_trichotomy i j with h | rfl | h
    · rw [hf_lt i j h]
      exact (existsLift i j h).choose_spec.1
    · rw [hf_eq]
      exact continuousOn_const
    · rw [hf_gt i j h, Set.inter_comm]
      exact (existsLift j i h).choose_spec.1.neg
  · intro i j x hi hj
    rcases lt_trichotomy i j with h | rfl | h
    · rw [hf_lt i j h]
      exact (existsLift i j h).choose_spec.2 x ⟨hi,hj⟩
    · rw [hf_eq, Pi.zero_apply, exp_zero]
      exact (T.val.self i x (((congrFun T.property i).symm ▸ hi))).symm
    · rw [hf_gt i j h, exp_neg, (existsLift j i h).choose_spec.2 x ⟨hj,hi⟩]
      exact (inverse_transition T j i x hj hi).symm
  · intro i j x
    rcases lt_trichotomy i j with h | rfl | h
    · rw [hf_lt i j h, hf_gt j i h]
    · simp [hf_eq]
    · rw [hf_gt i j h, hf_lt j i h, neg_neg]

theorem smoothLift : smoothLiftType.{u,v,w} := by
  intro E _ _ H _ I M _ _ V hV t g ht hg h x hx
  have htₓ := ht.continuousAt (hV.mem_nhds hx)
  have hgₓ := hg.contMDiffAt (hV.mem_nhds hx)
  have e := unitExp_localDiffeomorph (t x)
  have hs : ∀ᶠ y in nhds x, t y ∈ e.localInverse.target :=
    htₓ (e.localInverse.open_target.mem_nhds e.localInverse_mem_target)
  have he : (fun y => e.localInverse (g y)) =ᶠ[nhds x] t := by
    filter_upwards [hs, (hV.mem_nhds hx : ∀ᶠ y in nhds x, y ∈ V)] with y hy hyV
    rw [← h y hyV]
    exact e.localInverse_left_inv hy
  have hg' : ContMDiffAt (𝓡 1) 𝓘(ℝ, ℝ) ∞ e.localInverse (g x) := by
    rw [← h x hx]
    exact e.contMDiffAt_localInverse
  exact ((hg'.comp x hgₓ).congr_of_eventuallyEq he.symm).contMDiffWithinAt


open private nerveD_apply intersection_delete_mono
  from MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.CoverComplex

private lemma intConstant {A : Set X} (hA : ContractibleSpace A) {f : X → ℝ}
    (hf : ContinuousOn f A) (hint : ∀ x ∈ A, unitExpValue (f x) = 1) :
    ∃ n : ℤ, ∀ x ∈ A, (n : ℝ) = f x := by
  classical
  letI := hA
  let g (x : A) : ℤ := (unitExp_kernel (f x)).mp (hint x x.property) |>.choose
  have hg (x : A) : (g x : ℝ) = f x :=
    ((unitExp_kernel (f x)).mp (hint x x.property)).choose_spec.symm
  have hc : Continuous g := Real.isClosedEmbedding_intCast.isEmbedding.continuous_iff.mpr
    ((continuousOn_iff_continuous_domRestrict.mp hf).congr (fun x => (hg x).symm))
  let x₀ : A := Classical.choice inferInstance
  refine ⟨g x₀, fun x hx => ?_⟩
  have hh := (isPreconnected_univ.image g hc.continuousOn).subsingleton
    (x := g x₀) (y := g ⟨x, hx⟩) ⟨x₀, trivial, rfl⟩ ⟨⟨x,hx⟩, trivial, rfl⟩
  rw [hh, hg]

private lemma integralCochain {p : ℕ} (hU : GoodCover U) (f : Tuple ι p → X → ℝ)
    (hf : ∀ s, ContinuousOn (f s) (intersection (P := AbsolutePair X) U s))
    (hi : ∀ s x, x ∈ intersection (P := AbsolutePair X) U s → unitExpValue (f s x) = 1) :
    ∃ a : NerveCochain U p, ∀ s x, x ∈ intersection (P := AbsolutePair X) U s →
      (a.val s : ℝ) = f s x := by
  classical
  have hex (s : Tuple ι p) (h : (intersection (P := AbsolutePair X) U s).Nonempty) :=
    intConstant (hU p s h) (hf s) (hi s)
  let a (s : Tuple ι p) : ℤ :=
    if h : (intersection (P := AbsolutePair X) U s).Nonempty then (hex s h).choose else 0
  refine ⟨⟨a, fun s h => dite_eq_right h⟩, fun s x hx => ?_⟩
  change (a s : ℝ) = f s x
  rw [show a s = (hex s ⟨x,hx⟩).choose from dite_eq_left ⟨x,hx⟩]
  exact (hex s ⟨x,hx⟩).choose_spec x hx

private lemma atIndex {p : ℕ} (s : Tuple ι p) {x : X}
    (hx : x ∈ intersection (P := AbsolutePair X) U s) (i : Fin (p+1)) :
    x ∈ U.sets (s i) := Set.mem_iInter.mp hx i

private lemma memFace {p : ℕ} (s : Tuple ι (p+1)) {x : X}
    (hx : x ∈ intersection (P := AbsolutePair X) U s) (j : Fin (p+2)) :
    x ∈ intersection (P := AbsolutePair X) U (delete s j) :=
  intersection_delete_mono (P := AbsolutePair X) (U := U) s j hx

private lemma exp_defect {T : Presentation U} (t : Logarithms T)
    (i j k : ι) (x : X) (hi : x ∈ U.sets i) (hj : x ∈ U.sets j) (hk : x ∈ U.sets k) :
    unitExpValue (defect t i j k x) = 1 := by
  rw [defect, unitExp_add, exp_sub, t.exp_eq j k x hj hk, t.exp_eq i k x hi hk,
    t.exp_eq i j x hi hj, ← T.val.comp i j k x (((congrFun T.property i).symm ▸ hi)) (((congrFun T.property j).symm ▸ hj)) (((congrFun T.property k).symm ▸ hk))]
  simp [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc]

private lemma defect_continuous {T : Presentation U} (t : Logarithms T) (s : Tuple ι 2) :
    ContinuousOn (defect t (s 0) (s 1) (s 2)) (intersection (P := AbsolutePair X) U s) :=
  (((t.continuousOn (s 1) (s 2)).mono fun _ hx => ⟨atIndex s hx 1, atIndex s hx 2⟩).sub
    ((t.continuousOn (s 0) (s 2)).mono fun _ hx => ⟨atIndex s hx 0, atIndex s hx 2⟩)).add
    ((t.continuousOn (s 0) (s 1)).mono fun _ hx => ⟨atIndex s hx 0, atIndex s hx 1⟩)

theorem cocycle : cocycleType.{v,w} := by
  intro X ι _ U hU T t
  obtain ⟨a, ha⟩ := integralCochain hU (fun s => defect t (s 0) (s 1) (s 2))
    (defect_continuous t) (fun s x hx =>
      exp_defect t _ _ _ x (atIndex s hx 0) (atIndex s hx 1) (atIndex s hx 2))
  refine ⟨a, fun s x => ha s x x.property, ?_⟩
  apply Subtype.ext
  funext s
  by_cases h : (intersection (P := AbsolutePair X) U s).Nonempty
  · obtain ⟨x,hx⟩ := h
    change (nerveD (P := AbsolutePair X) ℤ U 2 a).val s = 0
    apply Int.cast_injective (α := ℝ)
    rw [nerveD_apply a s ⟨x,hx⟩]
    push_cast
    have hFace (j : Fin 4) :
        (a.val (delete s j) : ℝ) =
          defect t ((delete s j) 0) ((delete s j) 1) ((delete s j) 2) x :=
      ha _ x (memFace s hx j)
    simp only [hFace, Fin.sum_univ_succ, Fin.sum_univ_zero]
    change (1 : ℝ) * defect t (s 1) (s 2) (s 3) x +
      ((-1)^1 * defect t (s 0) (s 2) (s 3) x +
      ((-1)^2 * defect t (s 0) (s 1) (s 3) x +
      ((-1)^3 * defect t (s 0) (s 1) (s 2) x + 0))) = 0
    unfold defect
    ring
  · exact (nerveD (P := AbsolutePair X) ℤ U 2 a).property s h


private def singletonTuple (i : ι) : Tuple ι 0 :=
  OrderEmbedding.ofStrictMono (fun _ : Fin 1 => i) (by
    intro a b h
    exact (h.ne (Fin.ext (by omega))).elim)

private lemma singleContract (hU : GoodCover U) (i : ι) :
    (U.sets i).Nonempty → ContractibleSpace (U.sets i) := by
  have h : intersection (P := AbsolutePair X) U (singletonTuple i) = U.sets i := by
    ext x
    simp only [intersection, Set.mem_iInter, Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
    rfl
  rw [← h]
  exact hU 0 (singletonTuple i)

theorem frameIndependence : frameIndependenceType.{v,w} := by
  intro X _ ι _ U hU T S h t s a b ha hb
  obtain ⟨g, hg, hg_eq⟩ := h
  have hLift (i : ι) := liftOn (U.isOpen i) (singleContract hU i) (g i) (hg i)
  let l (i : ι) := (hLift i).choose
  have hl (i : ι) := (hLift i).choose_spec
  let d (i j : ι) (x : X) := l i x + t.value i j x - s.value i j x - l j x
  obtain ⟨k,hk⟩ := integralCochain (p := 1) hU (fun s => d (s 0) (s 1))
    (by
      intro p
      have m₀ : intersection (P := AbsolutePair X) U p ⊆ U.sets (p 0) :=
        fun _ hx => atIndex p hx 0
      have m₁ : intersection (P := AbsolutePair X) U p ⊆ U.sets (p 1) :=
        fun _ hx => atIndex p hx 1
      exact ((((hl _).1.mono m₀).add ((t.continuousOn _ _).mono (fun x hx => ⟨m₀ hx,m₁ hx⟩))).sub
        ((s.continuousOn _ _).mono (fun x hx => ⟨m₀ hx,m₁ hx⟩))).sub ((hl _).1.mono m₁))
    (by
      intro p x hx
      have hi := atIndex p hx 0
      have hj := atIndex p hx 1
      dsimp only [d]
      rw [exp_sub, exp_sub, unitExp_add, (hl _).2 _ hi, (hl _).2 _ hj,
        t.exp_eq _ _ _ hi hj, s.exp_eq _ _ _ hi hj, hg_eq _ _ _ hi hj]
      simp [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc])
  refine ⟨k, ?_⟩
  apply Subtype.ext
  funext p
  by_cases hp : (intersection (P := AbsolutePair X) U p).Nonempty
  · obtain ⟨x,hx⟩ := hp
    change a.val p - b.val p = (nerveD (P := AbsolutePair X) ℤ U 1 k).val p
    apply Int.cast_injective (α := ℝ)
    rw [nerveD_apply k p ⟨x,hx⟩]
    push_cast
    rw [ha p ⟨x,hx⟩, hb p ⟨x,hx⟩]
    have hFace (j : Fin 3) :
        (k.val (delete p j) : ℝ) = d ((delete p j) 0) ((delete p j) 1) x :=
      hk _ x (memFace p hx j)
    simp only [hFace, Fin.sum_univ_succ, Fin.sum_univ_zero]
    change defect t (p 0) (p 1) (p 2) x - defect s (p 0) (p 1) (p 2) x =
      1 * d (p 1) (p 2) x + ((-1)^1 * d (p 0) (p 2) x + ((-1)^2 * d (p 0) (p 1) x + 0))
    dsimp only [defect, d]
    ring
  · exact ((a-b).property p hp).trans
      ((nerveD (P := AbsolutePair X) ℤ U 1 k).property p hp).symm

open private coverGrid from MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.Augmentation

theorem comparison : comparisonType.{v,w} := by
  intro X ι _ U hU
  let K := coverGrid (P := AbsolutePair X) ℤ U
  obtain ⟨B⟩ := Geo0702.CoverComparison.relativeComparison ℤ (P := AbsolutePair X) U K
  obtain ⟨N⟩ := Geo0702.CoverComparison.nerveComparison ℤ U K hU
  exact ⟨⟨K, B, N, Geo0702.CoverComparison.absoluteBridge ℤ X⟩⟩


private def inclusionPullback {X P G : Type u}
    [TopologicalSpace X] [TopologicalSpace P] [TopologicalSpace G] [Group G]
    (B : PrincipalBundle G X P) (A : Set X) :
    (B.proj ⁻¹' A) ≃ₜ PullbackTotal B (Subtype.val : A → X) where
  toFun z := ⟨(⟨B.proj z, z.property⟩, z), rfl⟩
  invFun z := ⟨z.val.2, by
    change B.proj z.val.2 ∈ A
    rw [← z.property]
    exact z.val.1.property⟩
  left_inv _ := rfl
  right_inv z := Subtype.ext (Prod.ext (Subtype.ext z.property.symm) rfl)
  continuous_toFun := (((B.continuous_proj.comp continuous_subtype_val).subtype_mk _).prodMk
    continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_snd.comp continuous_subtype_val).subtype_mk _

private lemma chartOn {X P : Type u} [TopologicalSpace X] [TopologicalSpace P]
    [TopologicalSpace.MetrizableSpace X] (B : PrincipalBundle (ULift.{u} Circle) X P)
    (A : Set X) (hA : IsOpen A) (hC : A.Nonempty → ContractibleSpace A) :
    ∃ c : PrincipalChart B.proj B.action, c.baseSet = A := by
  by_cases hn : A.Nonempty
  · letI := TopologicalSpace.metrizableSpaceMetric X
    letI := hC hn
    let f : C(A, X) := ⟨Subtype.val, continuous_subtype_val⟩
    obtain ⟨e, he, equiv⟩ := Geo0702.Spin.HomotopyTransport.contractibleTrivialization B f
    refine ⟨⟨A, hA, (inclusionPullback B A).trans e, fun p => ?_, fun p g hp => ?_⟩, rfl⟩
    · exact congrArg Subtype.val (he (inclusionPullback B A p))
    · have h : inclusionPullback B A ⟨B.action.act p.val g, hp⟩ =
          (pullbackAction B f).act (inclusionPullback B A p) g :=
        Subtype.ext (Prod.ext (Subtype.ext (B.proj_act _ _)) rfl)
      simp only [Homeomorph.trans_apply, h]
      exact congrArg Prod.snd (equiv (inclusionPullback B A p) g)
  · haveI : IsEmpty A := ⟨fun x => hn ⟨x.val,x.property⟩⟩
    haveI : IsEmpty (B.proj ⁻¹' A) := ⟨fun x => hn ⟨B.proj x,x.property⟩⟩
    exact ⟨⟨A, hA, Homeomorph.empty, fun p => isEmptyElim p, fun p => isEmptyElim p⟩, rfl⟩

private lemma continuous_transition {G X P : Type u} [Group G] [TopologicalSpace G]
    [TopologicalSpace X] [TopologicalSpace P] (B : PrincipalBundle G X P)
    (i j : PrincipalChart B.proj B.action) : Continuous (PrincipalChart.transition i j) := by
  let F (x : (i.baseSet ∩ j.baseSet : Set X)) : B.proj ⁻¹' i.baseSet :=
    ⟨PrincipalChart.section j ⟨x, x.property.2⟩,
      by
        change B.proj (PrincipalChart.section j ⟨x, x.property.2⟩) ∈ i.baseSet
        exact (PrincipalChart.section_proj j ⟨x, x.property.2⟩).symm ▸ (show (x : X) ∈ i.baseSet from x.property.1)⟩
  have hF : Continuous F := by
    apply Continuous.subtype_mk
    exact continuous_subtype_val.comp (j.trivialization.symm.continuous.comp
      ((continuous_subtype_val.subtype_mk _).prodMk continuous_const))
  exact continuous_snd.comp (i.trivialization.continuous.comp hF)

theorem frames : framesType.{u,v} := by
  intro X _ _ P _ B ι _ U hU
  classical
  have h (i : ι) := chartOn B (U.sets i) (U.isOpen i) (singleContract hU i)
  let A (i : ι) := (h i).choose
  have hA (i : ι) := (h i).choose_spec
  let g (i j : ι) (x : X) : Circle := if hx : x ∈ U.sets i ∩ U.sets j then
    (PrincipalChart.transition (A i) (A j) ⟨x, (hA i).symm ▸ hx.1, (hA j).symm ▸ hx.2⟩).down else 1
  have g_eq (i j : ι) (x : X) (hi : x ∈ U.sets i) (hj : x ∈ U.sets j) :
      g i j x =
        (PrincipalChart.transition (A i) (A j) ⟨x, (hA i).symm ▸ hi, (hA j).symm ▸ hj⟩).down :=
    dite_eq_left ⟨hi,hj⟩
  let T : HermitianLine X ι :=
    ⟨U.sets, U.isOpen, U.covers, g, ?_, ?_, ?_⟩
  · refine ⟨A, ⟨T,rfl⟩, hA, fun i j x hi hj => ?_⟩
    change _ = ULift.up (g i j x)
    rw [g_eq i j x (hA i ▸ hi) (hA j ▸ hj)]
  · intro i j
    apply continuousOn_iff_continuous_domRestrict.mpr
    let F (x : (U.sets i ∩ U.sets j : Set X)) : ((A i).baseSet ∩ (A j).baseSet : Set X) :=
      ⟨x, (hA i).symm ▸ x.property.1, (hA j).symm ▸ x.property.2⟩
    exact (Homeomorph.ulift.continuous.comp ((continuous_transition B (A i) (A j)).comp
      (continuous_subtype_val.subtype_mk _ : Continuous F))).congr
        (fun x => (g_eq _ _ _ x.property.1 x.property.2).symm)
  · intro i x hi
    rw [g_eq _ _ _ hi hi]
    have hmem : x ∈ (A i).baseSet := (hA i).symm ▸ hi
    have hh : PrincipalChart.transition (A i) (A i) ⟨x,hmem,hmem⟩ = 1 := by
      let z := PrincipalChart.transition (A i) (A i) ⟨x,hmem,hmem⟩
      have hz : z * z = z := Geo0702.transitionCocycle B (A i) (A i) (A i) x hmem hmem hmem
      exact mul_left_cancel (hz.trans (mul_one z).symm)
    rw [hh]
    rfl
  · intro i j k x hi hj hk
    rw [g_eq _ _ _ hi hj, g_eq _ _ _ hj hk, g_eq _ _ _ hi hk]
    exact congrArg ULift.down (Geo0702.transitionCocycle B (A i) (A j) (A k) x
      ((hA i).symm ▸ hi) ((hA j).symm ▸ hj) ((hA k).symm ▸ hk))


private abbrev nerveComplex (M : Comparison U) := Extend M.nerve.complex

private def cochainCoords (M : Comparison U) (n : ℕ) :
    (nerveComplex M).X (n : ℤ) ≃ₗ[ℤ] NerveCochain U n :=
  (extendComponent M.nerve.complex n).toLinearEquiv.trans (M.nerve.coords n)

private lemma cochainCoords_d (M : Comparison U) (n : ℕ)
    (x : (nerveComplex M).X (n : ℤ)) :
    cochainCoords M (n+1) ((nerveComplex M).d (n : ℤ) ((n+1 : ℕ) : ℤ) x) =
      nerveD (P := AbsolutePair X) ℤ U n (cochainCoords M n x) := by
  change M.nerve.coords (n+1) ((extendComponent M.nerve.complex (n+1)).hom
    ((Extend M.nerve.complex).d (n : ℤ) ((n+1 : ℕ) : ℤ) x)) = _
  have h := M.nerve.complex.extend_d_eq embeddingUpNat
    (i := n) (j := n+1) (i' := (n : ℤ)) (j' := ((n+1 : ℕ) : ℤ)) rfl rfl
  rw [h]
  simp only [ModuleCat.comp_apply, extendComponent, Iso.inv_hom_id_apply]
  exact M.nerve.differential _ _

private def classIso (M : Comparison U) :=
  letI := M.emptyIso
  ordinaryToNerve M.relative M.nerve 2

private lemma coordsInjective (M : Comparison U) :
    Function.Injective (fun z => cochainCoords M 2 ((nerveComplex M).iCycles 2 z)) :=
  (cochainCoords M 2).injective.comp
    ((ModuleCat.mono_iff_injective ((nerveComplex M).iCycles 2)).mp inferInstance)

theorem classOfCocycle : classType.{v,w} := by
  intro X ι _ U a ha M
  let K := nerveComplex M
  let x := (cochainCoords M 2).symm a
  have hx : K.d 2 3 x = 0 := by
    apply (cochainCoords M 3).injective
    change cochainCoords M (2+1) (K.d (↑(2 : ℕ)) (↑(2+1 : ℕ)) x) = _
    rw [cochainCoords_d M 2, map_zero]
    rw [show cochainCoords M 2 x = a from (cochainCoords M 2).apply_symm_apply a]
    exact ha
  let xk : (K.sc 2).moduleCatLeftHomologyData.K := by
    change LinearMap.ker (K.d 2 ((up ℤ).next 2)).hom
    refine ⟨x, ?_⟩
    rw [LinearMap.mem_ker, (up ℤ).next_eq' (up_mk 2 3 rfl)]
    exact hx
  let z : K.cycles 2 := (K.sc 2).moduleCatCyclesIso.inv xk
  have hz : K.iCycles 2 z = x :=
    congrArg (fun k => k xk) (K.sc 2).moduleCatCyclesIso_inv_iCycles
  let c : Class X := ((classIso M).inv (K.homologyπ 2 z)).down
  have hc : (classIso M).hom (ULift.up c) = K.homologyπ 2 z :=
    Iso.inv_hom_id_apply (classIso M) _
  have ha' : cochainCoords M 2 (K.iCycles 2 z) = a := by rw [hz, LinearEquiv.apply_symm_apply]
  refine ⟨c, ⟨z, ha', hc⟩, ?_⟩
  rintro c' ⟨z', hz', hc'⟩
  have heq : z' = z := coordsInjective M (hz'.trans ha'.symm)
  exact ULift.up_injective ((ModuleCat.mono_iff_injective (classIso M).hom).mp inferInstance
    (hc'.trans ((congrArg (K.homologyπ 2) heq).trans hc.symm)))

private lemma represents_of_sub {M : Comparison U} {a b : NerveCochain U 2} {c : Class X}
    (k : NerveCochain U 1) (h : a - b = nerveD (P := AbsolutePair X) ℤ U 1 k)
    (hc : Represents M a c) : Represents M b c := by
  obtain ⟨z,hz,hc⟩ := hc
  let K := nerveComplex M
  let k' := (cochainCoords M 1).symm k
  refine ⟨z - K.toCycles 1 2 k', ?_, ?_⟩
  · change cochainCoords M 2 (K.iCycles 2 (z - K.toCycles 1 2 k')) = b
    rw [map_sub, map_sub, show K.iCycles 2 (K.toCycles 1 2 k') = K.d 1 2 k' from
      congrArg (fun f => f k') (K.toCycles_i (i := 1) (j := 2))]
    rw [show cochainCoords M 2 (K.iCycles 2 z) = a from hz]
    have hk' := cochainCoords_d M 1 k'
    change cochainCoords M 2 (K.d 1 2 k') = _ at hk'
    rw [hk', LinearEquiv.apply_symm_apply, ← h, sub_sub_cancel]
  · change (classIso M).hom (ULift.up c) = K.homologyπ 2 (z - K.toCycles 1 2 k')
    rw [map_sub, show K.homologyπ 2 (K.toCycles 1 2 k') = 0 from
      congrArg (fun f => f k') (K.toCycles_comp_homologyπ (i := 1) (j := 2)), sub_zero]
    exact hc

theorem coboundaryClass : coboundaryClassType.{v,w} := by
  intro X ι _ U M a b c h
  obtain ⟨k,hk⟩ := h
  refine ⟨represents_of_sub k hk, represents_of_sub (-k) ?_⟩
  rw [map_neg, ← hk, neg_sub]

private lemma represents_add {M : Comparison U} {a b : NerveCochain U 2} {c e : Class X}
    (hc : Represents M a c) (he : Represents M b e) : Represents M (a+b) (c+e) := by
  obtain ⟨zc,hzc,hc⟩ := hc
  obtain ⟨ze,hze,he⟩ := he
  refine ⟨zc + ze, ?_, ?_⟩
  · change cochainCoords M 2 ((nerveComplex M).iCycles 2 (zc + ze)) = _
    rw [map_add, map_add]
    exact congrArg₂ (· + ·) hzc hze
  · calc
      (classIso M).hom (ULift.up (c+e)) =
          (classIso M).hom (ULift.up c) + (classIso M).hom (ULift.up e) :=
        map_add ((classIso M).hom.hom) (ULift.up c) (ULift.up e)
      _ = _ := (congrArg₂ (· + ·) hc he).trans
        (map_add (((nerveComplex M).homologyπ 2).hom) zc ze).symm

theorem additivity : additivityType.{v,w} := by
  intro X ι _ U M T S W t s r h hU _ a b d c e ha hb hd hc he
  have mem_T (i : ι) (x : X) (hx : x ∈ U.sets i) : x ∈ T.val.baseSet i :=
    (congrFun T.property i).symm ▸ hx
  have mem_S (i : ι) (x : X) (hx : x ∈ U.sets i) : x ∈ S.val.baseSet i :=
    (congrFun S.property i).symm ▸ hx
  let TS : Presentation U := ⟨{
    baseSet := U.sets
    isOpen_baseSet := U.isOpen
    covers := U.covers
    g := fun i j x => T.val.g i j x * S.val.g i j x
    continuousOn_g := by
      intro i j
      have hT := T.val.continuousOn_g i j
      have hS := S.val.continuousOn_g i j
      simp only [T.property] at hT
      simp only [S.property] at hS
      exact hT.mul hS
    self := by
      intro i x hx
      rw [T.val.self i x (mem_T i x hx), S.val.self i x (mem_S i x hx), mul_one]
    comp := by
      intro i j k x hi hj hk
      rw [mul_mul_mul_comm, T.val.comp i j k x (mem_T i x hi) (mem_T j x hj) (mem_T k x hk),
        S.val.comp i j k x (mem_S i x hi) (mem_S j x hj) (mem_S k x hk)]
    }, rfl⟩
  let L : Logarithms TS := ⟨fun i j x => t.value i j x + s.value i j x,
    fun i j => (t.continuousOn i j).add (s.continuousOn i j),
    by
      intro i j x hi hj
      rw [unitExp_add, t.exp_eq i j x hi hj, s.exp_eq i j x hi hj],
    by simp [t.self, s.self],
    by intro i j x; rw [t.swap i j x, s.swap i j x, neg_add]⟩
  have hL : IsDefect L (a+b) := by
    intro p x
    change ((a.val p + b.val p : ℤ) : ℝ) = _
    rw [Int.cast_add, ha p x, hb p x]
    dsimp only [defect, L]
    ring
  have hChange : FrameChange TS W :=
    ⟨fun _ _ => 1, fun _ => continuousOn_const, fun i j x hi hj => by
      simpa [TS] using (h i j x hi hj).symm⟩
  obtain ⟨k,hk⟩ := frameIndependence hU hChange L r hL hd
  exact represents_of_sub k hk (represents_add hc he)


open P202Specs.CohomologyPairs P202Specs.RelativeSingularChains Opposite

variable {V : OpenCover Y κ}

private lemma represents_pullback (A : Comparison U) (B : Comparison V)
    (f : Subordinate (P := AbsolutePair X) (Q := AbsolutePair Y) U V)
    {b : NerveCochain V 2} {c : Class Y} (hc : Represents B b c) :
    Represents A (nervePullback ℤ f 2 b) (Geo0702.Cohomology.Spec.pullback ℤ f.map.map 2 c) := by
  letI := A.emptyIso
  letI := B.emptyIso
  obtain ⟨F, hF, hRel⟩ := Geo0702.CoverComparison.pullbackComparison
    ℤ A.grid B.grid A.relative B.relative f
  obtain ⟨g, hg, hNerve⟩ := Geo0702.CoverComparison.nerveNaturality
    ℤ A.grid B.grid A.nerve B.nerve f F hF
  let ex := embeddingUpNat.extendFunctor (ModuleCat.{max v w} ℤ)
  let g' : nerveComplex B ⟶ nerveComplex A := extendMap g embeddingUpNat
  let F' := ex.map (HomologicalComplex₂.total.map F (up ℕ))
  let r := (relativeCochainFunctor ℤ ℤ).map f.map.op
  let o := (ordinaryCochainFunctor ℤ ℤ).map f.map.map.op
  let L := lift.{0,v,w} ℤ
  let eA := homologyMap (ex.map A.nerve.comparison) 2
  let eB := homologyMap (ex.map B.nerve.comparison) 2
  have h₁ : homologyMap g' 2 ≫ eA = eB ≫ homologyMap F' 2 := by
    have h := congrArg (fun h => homologyMap (ex.map h) (2 : ℤ)) hNerve
    rw [Functor.map_comp, Functor.map_comp, homologyMap_comp, homologyMap_comp] at h
    exact h
  have h₂ : homologyMap ((liftCochain.{0,v,w} ℤ).map r) 2 ≫
      homologyMap A.relative.comparison 2 =
      homologyMap B.relative.comparison 2 ≫ homologyMap F' 2 := by
    have h := congrArg (fun h => homologyMap h (2 : ℤ)) hRel
    rw [homologyMap_comp, homologyMap_comp] at h
    exact h
  have h₃ : homologyMap r 2 ≫ homologyMap (emptyToAbsolute ℤ X) 2 =
      homologyMap (emptyToAbsolute ℤ Y) 2 ≫ homologyMap o 2 := by
    have h : r ≫ emptyToAbsolute ℤ X = emptyToAbsolute ℤ Y ≫ o :=
      (cochainSequenceMap ℤ ℤ f.map).comm₁₂
    rw [← homologyMap_comp, ← homologyMap_comp, h]
  letI := A.nerve.quasiIso
  letI : QuasiIso (ex.map A.nerve.comparison) :=
    (quasiIso_extendMap_iff A.nerve.comparison embeddingUpNat).2 A.nerve.quasiIso
  letI := B.nerve.quasiIso
  letI : QuasiIso (ex.map B.nerve.comparison) :=
    (quasiIso_extendMap_iff B.nerve.comparison embeddingUpNat).2 B.nerve.quasiIso
  have hIsoA : (classIso A).hom ≫ eA =
      L.map (inv (homologyMap (emptyToAbsolute ℤ X) 2)) ≫ (singularIso A.relative 2).hom := by
    change (L.map (inv (homologyMap (emptyToAbsolute ℤ X) 2)) ≫
      (singularIso A.relative 2).hom ≫ inv eA) ≫ eA = _
    simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  have hIsoB : (classIso B).hom ≫ eB =
      L.map (inv (homologyMap (emptyToAbsolute ℤ Y) 2)) ≫ (singularIso B.relative 2).hom := by
    change (L.map (inv (homologyMap (emptyToAbsolute ℤ Y) 2)) ≫
      (singularIso B.relative 2).hom ≫ inv eB) ≫ eB = _
    simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  have hSing : L.map (homologyMap r 2) ≫ (singularIso A.relative 2).hom =
      (singularIso B.relative 2).hom ≫ homologyMap F' 2 := by
    have hm := ShortComplex.mapHomologyIso_inv_naturality
      ((shortComplexFunctor _ (up ℤ) 2).map r) L
    change L.map (homologyMap r 2) ≫
        (((relativeCochains ℤ ℤ (AbsolutePair X)).sc 2).mapHomologyIso L).inv =
      (((relativeCochains ℤ ℤ (AbsolutePair Y)).sc 2).mapHomologyIso L).inv ≫
        homologyMap ((liftCochain.{0,v,w} ℤ).map r) 2 at hm
    change L.map (homologyMap r 2) ≫
      ((((relativeCochains ℤ ℤ (AbsolutePair X)).sc 2).mapHomologyIso L).inv ≫
        homologyMap A.relative.comparison 2) =
      ((((relativeCochains ℤ ℤ (AbsolutePair Y)).sc 2).mapHomologyIso L).inv ≫
        homologyMap B.relative.comparison 2) ≫ homologyMap F' 2
    rw [← Category.assoc, hm]
    simp only [Category.assoc, h₂]
  have hAbs : L.map (homologyMap o 2) ≫ L.map (inv (homologyMap (emptyToAbsolute ℤ X) 2)) =
      L.map (inv (homologyMap (emptyToAbsolute ℤ Y) 2)) ≫ L.map (homologyMap r 2) := by
    rw [← Functor.map_comp, ← Functor.map_comp]
    congr 1
    rw [← cancel_mono (homologyMap (emptyToAbsolute ℤ X) 2), Category.assoc,
      IsIso.inv_hom_id, Category.comp_id, Category.assoc, h₃, IsIso.inv_hom_id_assoc]
  have square : L.map (homologyMap o 2) ≫ (classIso A).hom =
      (classIso B).hom ≫ homologyMap g' 2 := by
    apply (cancel_mono eA).mp
    simp only [Category.assoc, hIsoA, h₁]
    rw [← Category.assoc, hAbs, Category.assoc, hSing, ← Category.assoc, ← hIsoB, Category.assoc]
  obtain ⟨z,hz,hc⟩ := hc
  refine ⟨cyclesMap g' 2 z, ?_, ?_⟩
  · have h := congrArg (fun k => k z) (cyclesMap_i g' (i := (2 : ℤ)))
    change (nerveComplex A).iCycles 2 (cyclesMap g' 2 z) =
      g'.f 2 ((nerveComplex B).iCycles 2 z) at h
    rw [h]
    have hmap : g'.f 2 =
        (extendComponent B.nerve.complex 2).hom ≫ g.f 2 ≫
          (extendComponent A.nerve.complex 2).inv :=
      extendMap_f g embeddingUpNat (i := (2 : ℕ)) (i' := (2 : ℤ)) rfl
    rw [hmap]
    simp only [ModuleCat.comp_apply]
    let y := (extendComponent B.nerve.complex 2).hom ((nerveComplex B).iCycles 2 z)
    exact (congrArg (A.nerve.coords 2)
      (Iso.inv_hom_id_apply (extendComponent A.nerve.complex 2) (g.f 2 y))).trans
      ((hg 2 y).trans (congrArg (nervePullback ℤ f 2) hz))
  · have h := congrArg (fun k => k (ULift.up c)) square
    have hn := congrArg (fun k => k z) (homologyπ_naturality g' (i := (2 : ℤ)))
    change (classIso A).hom (ULift.up (Geo0702.Cohomology.Spec.pullback ℤ f.map.map 2 c)) =
      (nerveComplex A).homologyπ 2 (cyclesMap g' 2 z)
    exact h.trans ((congrArg (homologyMap g' 2) hc).trans
      (by simpa only [ModuleCat.comp_apply] using hn))


private lemma defect_swap₀₁ {T : Presentation U} (t : Logarithms T)
    (i j k : ι) (x : X) : defect t j i k x = -defect t i j k x := by
  simp only [defect, t.swap i j x]
  ring

private lemma defect_swap₀₂ {T : Presentation U} (t : Logarithms T)
    (i j k : ι) (x : X) : defect t k j i x = -defect t i j k x := by
  simp only [defect, t.swap i j x, t.swap i k x, t.swap j k x]
  ring

private lemma defect_swap₁₂ {T : Presentation U} (t : Logarithms T)
    (i j k : ι) (x : X) : defect t i k j x = -defect t i j k x := by
  simp only [defect, t.swap j k x]
  ring

private lemma defect_perm {T : Presentation U} (t : Logarithms T)
    (a : Fin 3 → ι) (x : X) (e : Equiv.Perm (Fin 3)) :
    defect t (a (e 0)) (a (e 1)) (a (e 2)) x =
      (((e.sign : ℤˣ) : ℤ) : ℝ) * defect t (a 0) (a 1) (a 2) x := by
  induction e using Equiv.Perm.swap_induction_on' with
  | one => simp
  | mul_swap e i j hij ih =>
    rw [map_mul, Equiv.Perm.sign_swap hij, Units.val_mul, Int.cast_mul,
      Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, mul_comm _ (-1), mul_assoc,
      ← ih, neg_one_mul]
    simp only [Equiv.Perm.mul_apply]
    have H : ∀ i j : Fin 3, i ≠ j →
        defect t (a (e (Equiv.swap i j 0))) (a (e (Equiv.swap i j 1)))
          (a (e (Equiv.swap i j 2))) x = -defect t (a (e 0)) (a (e 1)) (a (e 2)) x := by
      intro i j hij
      fin_cases i <;> fin_cases j <;>
        first | exact (hij rfl).elim
              | exact defect_swap₀₁ t _ _ _ x
              | exact defect_swap₀₂ t _ _ _ x
              | exact defect_swap₁₂ t _ _ _ x
    exact H i j hij

private lemma defect_repeated {T : Presentation U} (t : Logarithms T)
    (a : Fin 3 → ι) (x : X) (h : ¬ Function.Injective a) :
    defect t (a 0) (a 1) (a 2) x = 0 := by
  classical
  obtain ⟨i,j,he,hne⟩ : ∃ i j, a i = a j ∧ i ≠ j := by
    simpa only [Function.Injective, not_forall, not_imp, exists_prop] using h
  have h₀₁ (h : a 0 = a 1) : defect t (a 0) (a 1) (a 2) x = 0 := by
    rw [h]; simp [defect, t.self]
  have h₀₂ (h : a 0 = a 2) : defect t (a 0) (a 1) (a 2) x = 0 := by
    rw [h, defect, t.swap (a 2) (a 1) x, t.self]
    ring
  have h₁₂ (h : a 1 = a 2) : defect t (a 0) (a 1) (a 2) x = 0 := by
    rw [h]; simp [defect, t.self]
  fin_cases i <;> fin_cases j <;>
    first
    | exact (hne rfl).elim
    | exact h₀₁ he
    | exact h₀₁ he.symm
    | exact h₀₂ he
    | exact h₀₂ he.symm
    | exact h₁₂ he
    | exact h₁₂ he.symm

open private sortingPerm_point from MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.CoverComplex

theorem naturality : naturalityType.{v,w} := by
  intro X Y _ ι κ _ _ U V hU A B f T S t s hTransition a b c ha hb hc
  classical
  let L : Logarithms T :=
    ⟨fun i j x => s.value (f.index i) (f.index j) (f.map.map x),
      fun i j => (s.continuousOn _ _).comp f.map.map.hom.continuous.continuousOn
        (fun x hx => ⟨f.mapsTo i hx.1, f.mapsTo j hx.2⟩),
      by
        intro i j x hi hj
        rw [s.exp_eq _ _ _ (f.mapsTo i hi) (f.mapsTo j hj)]
        exact (hTransition i j x hi hj).symm,
      fun i x => s.self _ _,
      fun i j x => s.swap _ _ _⟩
  have hL : IsDefect L (nervePullback ℤ f 2 b) := by
    intro p x
    have hn : (intersection (P := AbsolutePair X) U p).Nonempty := ⟨x,x.property⟩
    let idx : Fin 3 → κ := f.index ∘ p
    change ((if (intersection (P := AbsolutePair X) U p).Nonempty then
      if hinj : Function.Injective idx then
        (sortingPerm idx hinj).sign.val * b.val (sorted idx hinj) else 0 else 0 : ℤ) : ℝ) =
      defect s (idx 0) (idx 1) (idx 2) (f.map.map x)
    rw [ite_eq_left hn]
    by_cases hi : Function.Injective idx
    · rw [dite_eq_left hi, Int.cast_mul]
      let q := sorted idx hi
      have hx : f.map.map x ∈ intersection (P := AbsolutePair Y) V q := by
        apply Set.mem_iInter.mpr
        intro i
        have hm : q i ∈ Set.range idx := range_sorted idx hi ▸ Set.mem_range_self i
        obtain ⟨j, hj⟩ := hm
        rw [← hj]
        exact f.mapsTo (p j) (atIndex p x.property j)
      rw [hb q ⟨f.map.map x,hx⟩]
      have hp := defect_perm s q (f.map.map x) (sortingPerm idx hi)
      simpa only [q, sortingPerm_point] using hp.symm
    · rw [dite_eq_right hi, Int.cast_zero]
      exact (defect_repeated s idx (f.map.map x) hi).symm
  have hId : FrameChange T T :=
    ⟨fun _ _ => 1, fun _ => continuousOn_const, by simp⟩
  obtain ⟨k,hk⟩ := frameIndependence hU hId L t hL ha
  exact represents_of_sub k hk (represents_pullback A B f hc)


private lemma frameChangeOfCharts {X P : Type u} [TopologicalSpace X] [TopologicalSpace P]
    (B : PrincipalBundle (ULift.{u} Circle) X P) {U : OpenCover (TopCat.of X) ι}
    {T S : Presentation U} (A C : ι → PrincipalChart B.proj B.action)
    (mA : ∀ i, U.sets i ⊆ (A i).baseSet) (mC : ∀ i, U.sets i ⊆ (C i).baseSet)
    (hA : ∀ i j x (hi : x ∈ U.sets i) (hj : x ∈ U.sets j),
      PrincipalChart.transition (A i) (A j) ⟨x, mA i hi, mA j hj⟩ = ULift.up (T.val.g i j x))
    (hC : ∀ i j x (hi : x ∈ U.sets i) (hj : x ∈ U.sets j),
      PrincipalChart.transition (C i) (C j) ⟨x, mC i hi, mC j hj⟩ = ULift.up (S.val.g i j x)) :
    FrameChange T S := by
  classical
  let g (i : ι) (x : X) : Circle := if hx : x ∈ U.sets i then
    (PrincipalChart.transition (C i) (A i)
      ⟨x, mC i hx, mA i hx⟩).down else 1
  have g_eq (i : ι) (x : X) (hx : x ∈ U.sets i) :
      g i x = (PrincipalChart.transition (C i) (A i)
        ⟨x, mC i hx, mA i hx⟩).down := dite_eq_left hx
  refine ⟨g, ?_, ?_⟩
  · intro i
    apply continuousOn_iff_continuous_domRestrict.mpr
    let j (x : U.sets i) : ((C i).baseSet ∩ (A i).baseSet : Set X) :=
      ⟨x, mC i x.property, mA i x.property⟩
    exact (Homeomorph.ulift.continuous.comp ((continuous_transition B (C i) (A i)).comp
      (continuous_subtype_val.subtype_mk _ : Continuous j))).congr
        (fun x => (g_eq _ _ x.property).symm)
  · intro i j x hi hj
    have ai : x ∈ (A i).baseSet := mA i hi
    have aj : x ∈ (A j).baseSet := mA j hj
    have ci : x ∈ (C i).baseSet := mC i hi
    have cj : x ∈ (C j).baseSet := mC j hj
    have h := (Geo0702.transitionCocycle B (C i) (A i) (A j) x ci ai aj).trans
      (Geo0702.transitionCocycle B (C i) (C j) (A j) x ci cj aj).symm
    have eA : Specs.Geo0702.Core.Principal.PrincipalChart.transition (A i) (A j)
        ⟨(x : X), ai, aj⟩ = ULift.up (T.val.g i j x) := hA i j x hi hj
    have eC : Specs.Geo0702.Core.Principal.PrincipalChart.transition (C i) (C j)
        ⟨(x : X), ci, cj⟩ = ULift.up (S.val.g i j x) := hC i j x hi hj
    rw [eA, eC] at h
    rw [g_eq i x hi, g_eq j x hj]
    exact congrArg ULift.down h

theorem frameChanges : frameChangesType.{u,v} := by
  intro X P _ _ B ι _ U T S A C hA hC
  exact frameChangeOfCharts B A C
    (fun i _ hx => (hA.1 i).symm ▸ hx)
    (fun i _ hx => (hC.1 i).symm ▸ hx)
    (fun i j x hi hj => hA.2 i j x ((hA.1 i).symm ▸ hi) ((hA.1 j).symm ▸ hj))
    (fun i j x hi hj => hC.2 i j x ((hC.1 i).symm ▸ hi) ((hC.1 j).symm ▸ hj))

theorem refinementFrameChange : refinementFrameChangeType.{u,v} := by
  intro X P _ _ B ι κ _ _ U V f hf T S A C hA hC
  have hx (x : X) : f.map.map x = x := congrArg (fun g : TopCat.of X ⟶ TopCat.of X => g x) hf
  have mC (i : ι) : U.sets i ⊆ (C (f.index i)).baseSet := by
    intro x hxU
    have h := f.mapsTo i hxU
    rw [hx x] at h
    exact (hC.1 (f.index i)).symm ▸ h
  apply frameChangeOfCharts B A (fun i => C (f.index i))
    (fun i _ hx => (hA.1 i).symm ▸ hx) mC
  · exact fun i j x hi hj => hA.2 i j x ((hA.1 i).symm ▸ hi) ((hA.1 j).symm ▸ hj)
  · intro i j x hi hj
    change _ = ULift.up (S.val.g (f.index i) (f.index j) (f.map.map x))
    rw [hx x]
    exact hC.2 _ _ x (mC i hi) (mC j hj)

open private smooth_arg_at from MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.UnitCircle

theorem intrinsicSmoothLift : intrinsicSmoothLiftType.{u} := by
  intro X _ n a S V hV t g ht hg he p hp
  have htₚ : ContinuousAt t p := ht.continuousAt (hV.mem_nhds hp)
  refine ⟨htₚ, ?_⟩
  intro c hc hpc
  obtain ⟨W,hW,hpW,F,hF,hFg⟩ := (hg p hp).2 c hc hpc
  let θ : ℝ := 2 * Real.pi
  have hθ : θ ≠ 0 := by dsimp [θ]; positivity
  let z₀ : ℂ := g p
  have hnz : z₀ ≠ 0 := Circle.coe_ne_zero (g p)
  let D : Set ℂ := (fun z : ℂ => z / z₀) ⁻¹' Complex.slitPlane
  have hD : IsOpen D := Complex.isOpen_slitPlane.preimage (continuous_id.div_const _)
  have hcenter : z₀ ∈ D := by
    change z₀ / z₀ ∈ Complex.slitPlane
    rw [div_self hnz]
    exact Complex.one_mem_slitPlane
  let branch (z : ℂ) := (Complex.arg (z / z₀) + θ * t p) / θ
  have hbranch : ContDiffOn ℝ ∞ branch D := by
    intro z hz
    have hm := (smooth_arg_at hz).comp z (contDiff_id.div_const z₀).contDiffAt
    exact ((hm.add contDiffAt_const).div_const θ).contDiffWithinAt
  let W' := W ∩ F ⁻¹' D
  have hp' : (c p).val ∈ W' := ⟨hpW, by
    change F (c p).val ∈ D
    rw [hFg.eq_of_nhds]
    exact hcenter⟩
  refine ⟨W', hF.continuousOn.isOpen_inter_preimage hW hD, hp', branch ∘ F,
    hbranch.comp (hF.mono Set.inter_subset_left) (fun _ hy => hy.2), ?_⟩
  have hAngle : ContinuousAt (fun x => θ * t x - θ * t p) p :=
    (continuousAt_const.mul htₚ).sub continuousAt_const
  have hRange : ∀ᶠ x in nhds p, θ * t x - θ * t p ∈ Set.Ioo (-Real.pi) Real.pi := by
    apply hAngle
    apply isOpen_Ioo.mem_nhds
    simp [Real.pi_pos]
  filter_upwards [hFg, hRange, (hV.mem_nhds hp : ∀ᶠ x in nhds p, x ∈ V)] with x hxF hxArg hxV
  change branch (F (c x).val) = t x
  rw [hxF]
  have hrot : (g x : ℂ) / z₀ = (Circle.exp (θ * t x - θ * t p) : ℂ) := by
    rw [Circle.exp_sub]
    change (g x : ℂ) / (g p : ℂ) = _
    rw [← he x hxV, ← he p hp]
    rfl
  dsimp only [branch]
  rw [hrot, Circle.arg_exp hxArg.1 hxArg.2.le, sub_add_cancel, mul_div_cancel_left₀ _ hθ]


theorem naturalityOfFrameChange : naturalityOfFrameChangeType.{v,w} := by
  intro X Y _ ι κ _ _ U V hU M N f T S t s h a b c ha hb hc
  obtain ⟨l⟩ := logarithms hU (pullPresentation f S)
  obtain ⟨d, hd, _⟩ := cocycle hU l
  have hd' := naturality hU M N f l s (fun _ _ _ _ _ => rfl) hd hb hc
  obtain ⟨k,hk⟩ := frameIndependence hU h t l ha hd
  exact (coboundaryClass M ⟨k,hk⟩).mpr hd'

theorem refinement : refinementType.{v,w} := by
  intro X _ ι κ _ _ U V hU M N f hId T S t s h a b c e ha hb hc he
  have hE := naturalityOfFrameChange hU M N f t s h ha hb he
  rw [hId] at hE
  have hI : Geo0702.Cohomology.Spec.pullback ℤ (𝟙 X) 2 e = e := by
    simp [Geo0702.Cohomology.Spec.pullback, op_id]
  rw [hI] at hE
  obtain ⟨z,hza,hzc⟩ := hc
  obtain ⟨z',hz'a,hz'e⟩ := hE
  have hz : z = z' := coordsInjective M (hza.trans hz'a.symm)
  exact ULift.up_injective ((ModuleCat.mono_iff_injective (classIso M).hom).mp inferInstance
    (hzc.trans (hz ▸ hz'e.symm)))


theorem lineFrames : lineFramesType.{u,z,v} := by
  intro X _ _ J L ι _ U hU
  let T : Specs.Geo0702.Spin.LineBundles.Presentation
      (Specs.Geo0702.Spin.LineBundles.ContinuousRegularity (G := Circle) (X := X)) :=
    ⟨Specs.Geo0702.Spin.LineBundles.reindex L,
      (Specs.Geo0702.Spin.LineBundles.reindex L).continuousOn_g⟩
  obtain ⟨P, τ, B, hB⟩ :=
    (Geo0702.Spin.LineBundles.topologicalCorrespondence (X := X) (K := ℂ)).1 T
  letI := τ
  obtain ⟨A, S, hA, hS⟩ := frames B U hU
  exact ⟨P, τ, B, S, A, hB, hA, hS⟩

end Geo0702.LogClass
