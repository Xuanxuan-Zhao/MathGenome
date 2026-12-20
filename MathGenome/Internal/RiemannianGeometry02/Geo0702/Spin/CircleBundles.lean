import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Spin.CircleBundles
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.ChernNormalization
import Batteries.Tactic.OpenPrivate

noncomputable section

open CategoryTheory HomologicalComplex
open P202Specs.SmallChainHomology
open Geo0702.CoverComplex.Spec Geo0702.Augmentation.Spec Geo0702.LogClass.Spec
open Specs.Geo0702.Spin.UnitCircle Geo0702.Spin.UnitCircle
open scoped BigOperators

namespace Geo0702.CircleBundles

open private alternating alternating_increasing alternating_perm alternating_face_sum
  sortingPerm_point nerveD_apply zsign_mul from MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.CoverComplex
open private exp_zero exp_sub defect_perm defect_repeated from MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.LogClass

universe u v
variable {X : TopCat.{u}} {ι : Type v} [LinearOrder ι] {U : OpenCover X ι}

private lemma eval_alternating {n : ℕ} (a : NerveCochain U n) (s : Fin (n+1) → ι) :
    Spec.alternating a s = alternating a.val s := by
  classical
  by_cases h : Function.Injective s <;> simp [Spec.alternating, alternating, h]

private lemma eval_ordered {n : ℕ} (a : NerveCochain U n) (s : Tuple ι n) :
    Spec.alternating a s = a.val s :=
  (eval_alternating a s).trans (alternating_increasing a.val s)

private lemma eval_perm {n : ℕ} (a : NerveCochain U n) (s : Fin (n+1) → ι)
    (e : Equiv.Perm (Fin (n+1))) :
    Spec.alternating a (s ∘ e) = (e.sign : ℤ) • Spec.alternating a s := by
  simpa only [eval_alternating] using alternating_perm a.val s e

private lemma differential_eval {n : ℕ} (a : NerveCochain U n) (s : Fin (n+2) → ι)
    (x : X) (hx : ∀ j, x ∈ U.sets (s j)) :
    Spec.alternating (nerveD (P := AbsolutePair X) ℤ U n a) s =
      ∑ j : Fin (n+2), (-1 : ℤ)^j.val * Spec.alternating a (s ∘ j.succAbove) := by
  classical
  simp only [eval_alternating, zsign_mul, alternating_face_sum]
  by_cases h : Function.Injective s
  · have hn : (intersection (P := AbsolutePair X) U (sorted s h)).Nonempty := by
      refine ⟨x, Set.mem_iInter.mpr fun j => ?_⟩
      obtain ⟨k, hk⟩ := range_sorted s h ▸ Set.mem_range_self j
      rw [← hk]
      exact hx k
    simp only [alternating, dite_eq_left h, nerveD_apply _ _ hn, zsmul_eq_mul, Int.cast_id]
  · simp [alternating, h]

private lemma alternating₂_swap (a : NerveCochain U 2) (l i j : ι) :
    Spec.alternating a ![l,j,i] = -Spec.alternating a ![l,i,j] := by
  have h : (![l,i,j] : Fin 3 → ι) ∘ Equiv.swap 1 2 = ![l,j,i] := by
    funext k
    fin_cases k <;> rfl
  rw [← h, eval_perm, Equiv.Perm.sign_swap (by decide : (1 : Fin 3) ≠ 2)]
  simp

private lemma eval_quad (a : NerveCochain U 2) (l i j k : ι)
    (x : X) (hl : x ∈ U.sets l) (hi : x ∈ U.sets i)
    (hj : x ∈ U.sets j) (hk : x ∈ U.sets k) :
    Spec.alternating (nerveD (P := AbsolutePair X) ℤ U 2 a) ![l,i,j,k] =
      Spec.alternating a ![i,j,k] - Spec.alternating a ![l,j,k] +
        Spec.alternating a ![l,i,k] - Spec.alternating a ![l,i,j] := by
  rw [differential_eval a ![l,i,j,k] x (by intro m; fin_cases m <;> assumption),
    Fin.sum_univ_four]
  have h₀ : (![l,i,j,k] : Fin 4 → ι) ∘ (0 : Fin 4).succAbove = ![i,j,k] := by
    funext m; fin_cases m <;> rfl
  have h₁ : (![l,i,j,k] : Fin 4 → ι) ∘ (1 : Fin 4).succAbove = ![l,j,k] := by
    funext m; fin_cases m <;> rfl
  have h₂ : (![l,i,j,k] : Fin 4 → ι) ∘ (2 : Fin 4).succAbove = ![l,i,k] := by
    funext m; fin_cases m <;> rfl
  have h₃ : (![l,i,j,k] : Fin 4 → ι) ∘ (3 : Fin 4).succAbove = ![l,i,j] := by
    funext m; fin_cases m <;> rfl
  rw [h₀, h₁, h₂, h₃]
  norm_num
  ring

private lemma eval_triple (b : NerveCochain U 1) (i j k : ι)
    (x : X) (hi : x ∈ U.sets i) (hj : x ∈ U.sets j) (hk : x ∈ U.sets k) :
    Spec.alternating (nerveD (P := AbsolutePair X) ℤ U 1 b) ![i,j,k] =
      Spec.alternating b ![j,k] - Spec.alternating b ![i,k] + Spec.alternating b ![i,j] := by
  rw [differential_eval b ![i,j,k] x (by intro m; fin_cases m <;> assumption),
    Fin.sum_univ_three]
  have h₀ : (![i,j,k] : Fin 3 → ι) ∘ (0 : Fin 3).succAbove = ![j,k] := by
    funext m; fin_cases m <;> rfl
  have h₁ : (![i,j,k] : Fin 3 → ι) ∘ (1 : Fin 3).succAbove = ![i,k] := by
    funext m; fin_cases m <;> rfl
  have h₂ : (![i,j,k] : Fin 3 → ι) ∘ (2 : Fin 3).succAbove = ![i,j] := by
    funext m; fin_cases m <;> rfl
  rw [h₀, h₁, h₂]
  norm_num
  ring

private lemma partitionLog_sum (ρ : PartitionOfUnity ι X Set.univ) (a : NerveCochain U 2)
    (i j : ι) (x : X) :
    Spec.partitionLog ρ a i j x =
      ∑ l ∈ ρ.finsupport x, ρ l x * (Spec.alternating a ![l,i,j] : ℝ) :=
  (ρ.sum_finsupport_smul_eq_finsum (x₀ := x) (fun l _ => (Spec.alternating a ![l,i,j] : ℝ))).symm

private lemma partitionLog_δ (ρ : PartitionOfUnity ι X Set.univ) (hρ : ρ.IsSubordinate U.sets)
    (a : NerveCochain U 2) (ha : nerveD (P := AbsolutePair X) ℤ U 2 a = 0)
    (i j k : ι) (x : X) (hi : x ∈ U.sets i) (hj : x ∈ U.sets j) (hk : x ∈ U.sets k) :
    Spec.partitionLog ρ a j k x - Spec.partitionLog ρ a i k x + Spec.partitionLog ρ a i j x =
      (Spec.alternating a ![i,j,k] : ℝ) := by
  classical
  simp only [partitionLog_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  calc
    _ = ∑ l ∈ ρ.finsupport x, ρ l x * (Spec.alternating a ![i,j,k] : ℝ) := by
      apply Finset.sum_congr rfl
      intro l hl
      have hl' := hρ l ((ρ.mem_fintsupport_iff x l).mp (ρ.finsupport_subset_fintsupport x hl))
      have he := eval_quad a l i j k x hl' hi hj hk
      rw [ha, show Spec.alternating (0 : NerveCochain U 3) ![l,i,j,k] = 0 by
        simp [Spec.alternating]] at he
      have hc := congrArg (fun z : ℤ => (z : ℝ)) he
      push_cast at hc
      rw [← mul_sub, ← mul_add]
      congr 1
      linarith
    _ = _ := by rw [← Finset.sum_mul, ρ.sum_finsupport (Set.mem_univ x), one_mul]

theorem realize : Spec.realizeType.{u,v} := by
  intro X ι _ U ρ hρ a ha
  classical
  let t := Spec.partitionLog ρ a
  have hself (i : ι) (x : X) : t i i x = 0 := by
    have h (l : ι) : ¬ Function.Injective (![l,i,i] : Fin 3 → ι) :=
      fun h => (by decide : (1 : Fin 3) ≠ 2) (h rfl)
    simp [t, Spec.partitionLog, Spec.alternating, h]
  have hswap (i j : ι) (x : X) : t j i x = -t i j x := by
    change Spec.partitionLog ρ a j i x = - Spec.partitionLog ρ a i j x
    rw [partitionLog_sum, partitionLog_sum, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro l _
    rw [alternating₂_swap, Int.cast_neg, mul_neg]
  have ht (i j : ι) : Continuous (t i j) :=
    ρ.continuous_finsum_smul (g := fun l _ => (Spec.alternating a ![l,i,j] : ℝ))
      (fun _ _ _ => continuousAt_const)
  let T : Presentation U := ⟨{
    baseSet := U.sets
    isOpen_baseSet := U.isOpen
    covers := U.covers
    g := fun i j x => unitExpValue (t i j x)
    continuousOn_g := fun i j => (unitExp_covering.continuous.comp (ht i j)).continuousOn
    self := fun i x _ => by rw [hself, exp_zero]
    comp := fun i j k x hi hj hk => by
      rw [← unitExp_add]
      have h := partitionLog_δ ρ hρ a ha i j k x hi hj hk
      rw [show t i j x + t j k x = t i k x + (Spec.alternating a ![i,j,k] : ℝ) by
        change Spec.partitionLog ρ a i j x + Spec.partitionLog ρ a j k x = _
        linarith only [h],
        unitExp_add, (unitExp_kernel _).mpr ⟨_, rfl⟩, mul_one]
  }, rfl⟩
  refine ⟨T, ⟨t, fun i j => (ht i j).continuousOn, fun _ _ _ _ _ => rfl, hself, hswap⟩, rfl, ?_⟩
  intro s x
  have hx := Set.mem_iInter.mp (show x.val ∈ intersection (P := AbsolutePair X) U s from x.prop)
  have htup : (![s 0,s 1,s 2] : Fin 3 → ι) = s := by
    funext j
    fin_cases j <;> rfl
  change (a.val s : ℝ) = t (s 1) (s 2) x - t (s 0) (s 2) x + t (s 0) (s 1) x
  rw [partitionLog_δ ρ hρ a ha _ _ _ _ (hx 0) (hx 1) (hx 2), htup, eval_ordered]

private lemma defect_eval {T : Presentation U} (t : Logarithms T)
    {a : NerveCochain U 2} (ha : IsDefect t a) (s : Fin 3 → ι)
    (x : X) (hx : ∀ j, x ∈ U.sets (s j)) :
    (Spec.alternating a s : ℝ) = defect t (s 0) (s 1) (s 2) x := by
  classical
  by_cases h : Function.Injective s
  · rw [Spec.alternating, dite_eq_left h, Int.cast_mul]
    have hx' : x ∈ intersection (P := AbsolutePair X) U (sorted s h) := by
      apply Set.mem_iInter.mpr
      intro j
      obtain ⟨k, hk⟩ := range_sorted s h ▸ Set.mem_range_self j
      rw [← hk]
      exact hx k
    rw [ha _ ⟨x, hx'⟩]
    simpa only [sortingPerm_point] using (defect_perm t (sorted s h) x (sortingPerm s h)).symm
  · rw [Spec.alternating, dite_eq_right h, Int.cast_zero, defect_repeated t s x h]

omit [LinearOrder ι] in
/-- Weighted local functions extend over the complement of the supporting
open set inside the domain of the sum. -/
private lemma weighted_local_sum (ρ : PartitionOfUnity ι X Set.univ)
    (hρ : ρ.IsSubordinate U.sets) {V : Set X} (hV : IsOpen V) (g : ι → X → ℝ)
    (hg : ∀ l, ContinuousOn (g l) (U.sets l ∩ V)) :
    ContinuousOn (fun x => ∑ᶠ l, ρ l x * g l x) V := by
  rw [continuousOn_iff_continuous_domRestrict]
  change Continuous (fun x : V => ∑ᶠ l, ρ l x.val * g l x.val)
  apply continuous_finsum
  · intro l
    apply continuous_of_tsupport
    intro x hx
    have hs : tsupport (fun y : V => ρ l y.val * g l y.val) ⊆
        Subtype.val ⁻¹' tsupport (ρ l) := by
      apply closure_minimal _ (isClosed_closure.preimage continuous_subtype_val)
      intro y hy
      exact subset_closure (fun hn => hy (mul_eq_zero_of_left hn _))
    have hx' : x.val ∈ U.sets l ∩ V := ⟨hρ l (hs hx), x.property⟩
    exact ((ρ l).continuous.comp continuous_subtype_val).continuousAt.mul
      (((hg l).continuousAt (((U.isOpen l).inter hV).mem_nhds hx')).comp
        continuous_subtype_val.continuousAt)
  · apply (ρ.locallyFinite.preimage_continuous (continuous_subtype_val : Continuous (Subtype.val : V → X))).subset
    intro l x hx
    exact fun hn => hx (mul_eq_zero_of_left hn _)

theorem trivialize : Spec.trivializeType.{u,v} := by
  intro X ι _ U ρ hρ T t b hb
  classical
  let g (i j : ι) (x : X) := t.value i j x - (Spec.alternating b ![i,j] : ℝ)
  have hg (i j : ι) : ContinuousOn (g i j) (U.sets i ∩ U.sets j) :=
    (t.continuousOn i j).sub continuousOn_const
  have δg (i j k : ι) (x : X) (hi : x ∈ U.sets i) (hj : x ∈ U.sets j) (hk : x ∈ U.sets k) :
      g j k x - g i k x + g i j x = 0 := by
    have h := defect_eval t hb ![i,j,k] x (by intro m; fin_cases m <;> assumption)
    rw [eval_triple b i j k x hi hj hk] at h
    push_cast at h
    change _ = t.value j k x - t.value i k x + t.value i j x at h
    dsimp only [g]
    linarith
  let s (i : ι) (x : X) : ℝ := ∑ᶠ l, ρ l x * g l i x
  refine ⟨s, fun i => weighted_local_sum ρ hρ (U.isOpen i) (fun l => g l i) (fun l => hg l i), ?_⟩
  intro i j x hi hj
  have hs (i : ι) : s i x = ∑ l ∈ ρ.finsupport x, ρ l x * g l i x :=
    (ρ.sum_finsupport_smul_eq_finsum (x₀ := x) (fun l => g l i)).symm
  have hdiff : s j x - s i x = g i j x := by
    rw [hs, hs, ← Finset.sum_sub_distrib]
    calc
      _ = ∑ l ∈ ρ.finsupport x, ρ l x * g i j x := by
        apply Finset.sum_congr rfl
        intro l hl
        have hl' := hρ l ((ρ.mem_fintsupport_iff x l).mp (ρ.finsupport_subset_fintsupport x hl))
        rw [← mul_sub]
        congr 1
        linarith only [δg l i j x hl' hi hj]
      _ = _ := by rw [← Finset.sum_mul, ρ.sum_finsupport (Set.mem_univ x), one_mul]
  rw [hdiff, show g i j x = t.value i j x - (Spec.alternating b ![i,j] : ℝ) from rfl,
    exp_sub, (unitExp_kernel _).mpr ⟨_, rfl⟩, div_one, t.exp_eq i j x hi hj]

open private nerveComplex cochainCoords cochainCoords_d classIso from MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.LogClass
open private cochain_boundary_iff from MathGenome.Internal.RiemannianGeometry02.Geo0702.Topology.Thom
open private logClassUnique from MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.ChernNormalization

private lemma represents_sub {B : Comparison U} {a d : NerveCochain U 2} {c e : Class X}
    (ha : Represents B a c) (hd : Represents B d e) : Represents B (a-d) (c-e) := by
  obtain ⟨za, hza, hca⟩ := ha
  obtain ⟨zd, hzd, hcd⟩ := hd
  refine ⟨za-zd, ?_, ?_⟩
  · change cochainCoords B 2 ((nerveComplex B).iCycles 2 (za-zd)) = a-d
    rw [map_sub, map_sub]
    exact congrArg₂ (· - ·) hza hzd
  · change (classIso B).hom (ULift.up (c-e)) = (nerveComplex B).homologyπ 2 (za-zd)
    rw [map_sub]
    exact (map_sub (classIso B).hom.hom (ULift.up c) (ULift.up e)).trans
      (congrArg₂ (· - ·) hca hcd)

private lemma boundary_of_represents_zero {B : Comparison U} {a : NerveCochain U 2}
    (ha : Represents B a 0) : ∃ b : NerveCochain U 1, nerveD (P := AbsolutePair X) ℤ U 1 b = a := by
  obtain ⟨z, hz, hp⟩ := ha
  change (classIso B).hom.hom 0 = (nerveComplex B).homologyπ 2 z at hp
  rw [map_zero] at hp
  obtain ⟨b, hb⟩ := (cochain_boundary_iff (nerveComplex B) (i := 1) (j := 2) (k := 3)
    ((ComplexShape.up ℤ).prev_eq' (by rfl)) ((ComplexShape.up ℤ).next_eq' (by rfl)) z).mp hp.symm
  refine ⟨cochainCoords B 1 b, ?_⟩
  have hd := cochainCoords_d B 1 b
  change cochainCoords B 2 ((nerveComplex B).d 1 2 b) = _ at hd
  rw [← hd, hb]
  exact hz

private lemma exists_representative (B : Comparison U) (c : Class X) :
    ∃ a : NerveCochain U 2, nerveD (P := AbsolutePair X) ℤ U 2 a = 0 ∧ Represents B a c := by
  obtain ⟨z, hz⟩ := (ModuleCat.epi_iff_surjective ((nerveComplex B).homologyπ 2)).mp
    inferInstance ((classIso B).hom (ULift.up c))
  refine ⟨cochainCoords B 2 ((nerveComplex B).iCycles 2 z), ?_, ⟨z, rfl, hz.symm⟩⟩
  have hd := cochainCoords_d B 2 ((nerveComplex B).iCycles 2 z)
  change cochainCoords B 3 ((nerveComplex B).d 2 3 ((nerveComplex B).iCycles 2 z)) = _ at hd
  rw [← hd, show (nerveComplex B).d 2 3 ((nerveComplex B).iCycles 2 z) = 0 from
    congrArg (fun f => f z) ((nerveComplex B).iCycles_d 2 3), map_zero]

open Geo0702.ChernNormalization.Spec (IsComplexThom firstChern)
open Specs.Geo0702.Spin.Lines (HermitianLine UnitTransitions)

private def differencePresentation (T S : Presentation U) : Presentation U := by
  have mt (i : ι) (x : X) (h : x ∈ U.sets i) : x ∈ T.val.baseSet i :=
    (congrFun T.property i).symm ▸ h
  have ms (i : ι) (x : X) (h : x ∈ U.sets i) : x ∈ S.val.baseSet i :=
    (congrFun S.property i).symm ▸ h
  refine ⟨⟨U.sets, U.isOpen, U.covers, fun i j x => T.val.g i j x / S.val.g i j x,
    ?_, ?_, ?_⟩, rfl⟩
  · intro i j
    rw [show (fun x => T.val.g i j x / S.val.g i j x) =
      (fun x => T.val.g i j x * (S.val.g i j x)⁻¹) from funext (fun _ => div_eq_mul_inv _ _)]
    exact ((T.val.continuousOn_g i j).mono (fun x h => ⟨mt i x h.1, mt j x h.2⟩)).mul
      (((S.val.continuousOn_g i j).mono (fun x h => ⟨ms i x h.1, ms j x h.2⟩)).inv)
  · intro i x hi
    rw [T.val.self i x (mt i x hi), S.val.self i x (ms i x hi), div_one]
  · intro i j k x hi hj hk
    rw [div_mul_div_comm, T.val.comp i j k x (mt i x hi) (mt j x hj) (mt k x hk),
      S.val.comp i j k x (ms i x hi) (ms j x hj) (ms k x hk)]

private def differenceLog {T S : Presentation U} (t : Logarithms T) (s : Logarithms S) :
    Logarithms (differencePresentation T S) where
  value i j x := t.value i j x - s.value i j x
  continuousOn i j := (t.continuousOn i j).sub (s.continuousOn i j)
  exp_eq i j x hi hj := by
    change unitExpValue (t.value i j x - s.value i j x) = T.val.g i j x / S.val.g i j x
    rw [exp_sub, t.exp_eq i j x hi hj, s.exp_eq i j x hi hj]
  self i x := by rw [t.self, s.self, sub_self]
  swap i j x := by rw [t.swap i j, s.swap i j, neg_sub_neg, neg_sub]

private lemma same_cover_injective [LocallyPathConnectedSpace X] (hU : GoodCover U)
    (ρ : PartitionOfUnity ι X Set.univ) (hρ : ρ.IsSubordinate U.sets)
    {T S : Presentation U} (hT : ∃ c, IsComplexThom T.val c)
    (hS : ∃ c, IsComplexThom S.val c)
    (he : firstChern T.val hT = firstChern S.val hS) : FrameChange T S := by
  obtain ⟨B⟩ := Geo0702.LogClass.comparison U hU
  obtain ⟨t⟩ := Geo0702.LogClass.logarithms hU T
  obtain ⟨s⟩ := Geo0702.LogClass.logarithms hU S
  obtain ⟨a, ha, _⟩ := Geo0702.LogClass.cocycle hU t
  obtain ⟨d, hd, _⟩ := Geo0702.LogClass.cocycle hU s
  have hc := represents_sub (Geo0702.ChernNormalization.normalization hU B t ha hT)
    (Geo0702.ChernNormalization.normalization hU B s hd hS)
  rw [he, sub_self] at hc
  obtain ⟨b, hb⟩ := boundary_of_represents_zero hc
  have hdef : IsDefect (differenceLog t s) (nerveD (P := AbsolutePair X) ℤ U 1 b) := by
    rw [hb]
    intro q x
    change ((a.val q - d.val q : ℤ) : ℝ) = _
    rw [Int.cast_sub, ha q x, hd q x]
    simp only [defect, differenceLog]
    ring
  obtain ⟨r, hr, htr⟩ := trivialize U ρ hρ _ b hdef
  refine ⟨fun i x => unitExpValue (r i x),
    fun i => unitExp_covering.continuous.comp_continuousOn (hr i), ?_⟩
  intro i j x hi hj
  have h := htr i j x hi hj
  change T.val.g i j x / S.val.g i j x = _ at h
  rw [exp_sub] at h
  have hh := congrArg (fun z : Circle => z * S.val.g i j x * unitExpValue (r i x)) h
  simpa [div_mul_cancel_right, mul_comm, mul_left_comm, mul_assoc, div_eq_mul_inv] using hh

private theorem hasThom (hU : GoodCover U) (T : Presentation U) :
    ∃ c, IsComplexThom T.val c := by
  apply ExistsUnique.exists (Geo0702.ChernNormalization.thomExistence T.val _)
  intro p q
  change (⋂ j, T.val.baseSet (q j)).Nonempty → ContractibleSpace (⋂ j, T.val.baseSet (q j))
  rw [T.property]
  exact hU p q

private lemma same_cover_surjective (hU : GoodCover U) (ρ : PartitionOfUnity ι X Set.univ)
    (hρ : ρ.IsSubordinate U.sets) (c : Class X) :
    ∃ (T : Presentation U) (hT : ∃ z, IsComplexThom T.val z), firstChern T.val hT = c := by
  obtain ⟨B⟩ := Geo0702.LogClass.comparison U hU
  obtain ⟨a, hd, hc⟩ := exists_representative B c
  obtain ⟨T, t, _, ht⟩ := realize U ρ hρ a hd
  let hT := hasThom hU T
  exact ⟨T, hT, logClassUnique hU B t ht
    (Geo0702.ChernNormalization.normalization hU B t ht hT) hc⟩

section Thom

open Bundle
open P202Specs.RelativeSingularChains P202Specs.CohomologyPairs
open Geo0702.ThomData.Spec (bundlePair eulerClass)
open Geo0702.Thom.Spec (BundleMap)
open Geo0702.TriangleThom.Spec (Total linePair)
open Specs.Geo0702.Spin.Lines (lineCore)
open Specs.Geo0702.Spin.LineBundles (ContinuousRegularity Isomorphic anchor mem_anchor pull matrix)
open private RealFibre RealTotal complexTotalHomeomorph
  realAtlas complexPlaneOrientation planeBasis basisRay wedge_ne_zero wedge_rotation planePairIso
  isComplexThom_iff from MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.ChernNormalization
open Geo0702.Cohomology.Spec (relativePullback forgetRelative)

universe w
variable {Y : TopCat.{u}} {κ : Type w}
attribute [local instance] Geo0702.ChernNormalization.instAddCommGroupRealFibre
  Geo0702.ChernNormalization.instModuleRealRealFibre
  Geo0702.ChernNormalization.instTopologicalSpaceRealTotal

private abbrev realThom (L : HermitianLine X ι) :=
  Geo0702.Thom.thomClass ℤ (realAtlas L) (by decide : 0 < 2) (complexPlaneOrientation L)

private def lineChern (L : HermitianLine X ι) : Class X :=
  eulerClass ℤ (realAtlas L) (realThom L)

omit [LinearOrder ι] in
private theorem lineChern_eq (L : HermitianLine X ι) (h : ∃ c, IsComplexThom L c) :
    lineChern L = firstChern L h := by
  let c := Classical.choose h
  let e := (planePairIso L).hom
  have hc := (isComplexThom_iff L c).1 (Classical.choose_spec h)
  obtain ⟨_, ht, hu⟩ := Geo0702.Thom.thomClass_existsUnique ℤ (realAtlas L)
    (by decide : 0 < 2) (complexPlaneOrientation L)
  have hcanon : realThom L = relativePullback ℤ e 2 c :=
    (hu _ (Geo0702.Thom.thomClass_normalized ℤ (realAtlas L) (by decide)
      (complexPlaneOrientation L))).trans (hu _ hc).symm
  have hn := ((P202.CohomologyPairs.long_exact ℤ ℤ).choose_spec.2 _ _ e).1 (2 : ℤ)
  have hf : Geo0702.Cohomology.Spec.pullback ℤ e.map 2 (forgetRelative ℤ (linePair L) 2 c) =
      forgetRelative ℤ (bundlePair (realAtlas L)) 2 (relativePullback ℤ e 2 c) :=
    congrArg (fun a => a c) hn
  have hz : Geo0702.ThomData.Spec.zeroSection (realAtlas L) ≫ e.map =
      Geo0702.ChernNormalization.Spec.zeroSection L := by
    apply TopCat.ext
    intro x
    rfl
  rw [lineChern, hcanon]
  change Geo0702.Cohomology.Spec.pullback ℤ
    (Geo0702.ThomData.Spec.zeroSection (realAtlas L)) 2
    (forgetRelative ℤ (bundlePair (realAtlas L)) 2 (relativePullback ℤ e 2 c)) = _
  rw [← hf]
  change (((ordinaryCohomologyFunctor ℤ ℤ 2).map e.map.op) ≫
    ((ordinaryCohomologyFunctor ℤ ℤ 2).map
      (Geo0702.ThomData.Spec.zeroSection (realAtlas L)).op)) _ = _
  rw [← Functor.map_comp, ← op_comp, hz]
  rfl

variable (L : HermitianLine X ι) (N : HermitianLine Y κ) (f : X ⟶ Y)

private abbrev complexTotalMap (b : X → Circle) (z : Total L) : Total N :=
  ⟨f z.proj, (b z.proj : ℂ) * (show ℂ from z.snd)⟩

omit [LinearOrder ι] in
private theorem complexTotalMap_continuous (b : X → Circle)
    (hb : ∀ i j, ContinuousOn (matrix L (pull N f f.hom.continuous) b i j)
      ((pull N f f.hom.continuous).baseSet i ∩ L.baseSet j)) :
    Continuous (complexTotalMap L N f b) := by
  rw [continuous_iff_continuousAt]
  intro z
  let i := anchor N (f z.proj)
  let j := anchor L z.proj
  let P := pull N f f.hom.continuous
  have hi : f z.proj ∈ N.baseSet i := mem_anchor N _
  have hj : z.proj ∈ L.baseSet j := mem_anchor L _
  have hmat : ContinuousAt (matrix L P b i j) z.proj :=
    (hb i j).continuousAt (((P.isOpen_baseSet i).inter (L.isOpen_baseSet j)).mem_nhds ⟨hi,hj⟩)
  have hc : ContinuousAt (fun v : Total L => ((matrix L P b i j v.proj : Circle) : ℂ)) z :=
    continuous_subtype_val.continuousAt.comp (hmat.comp (lineCore L).continuous_proj.continuousAt)
  have hd : ContinuousAt (fun v : Total L => ((lineCore L).localTriv j v).2) z :=
    continuous_snd.continuousAt.comp
      (((lineCore L).localTriv j).continuousAt (by exact hj))
  refine (FiberBundle.continuousAt_totalSpace ℂ _).mpr
    ⟨f.hom.continuous.continuousAt.comp (lineCore L).continuous_proj.continuousAt, ?_⟩
  apply (hc.mul hd).congr_of_eventuallyEq
  have hneigh : P.baseSet i ∩ L.baseSet j ∈ nhds z.proj :=
    ((P.isOpen_baseSet i).inter (L.isOpen_baseSet j)).mem_nhds ⟨hi,hj⟩
  filter_upwards [(lineCore L).continuous_proj.continuousAt.preimage_mem_nhds hneigh] with v hv
  have hm : anchor P v.proj = anchor N (f v.proj) := rfl
  change (N.g i (anchor N (f v.proj)) (f v.proj) : ℂ) * ((b v.proj : ℂ) * (show ℂ from v.snd)) =
    ((matrix L P b i j v.proj : Circle) : ℂ) * ((L.g j (anchor L v.proj) v.proj : ℂ) * (show ℂ from v.snd))
  have heq := L.comp (anchor L v.proj) j (anchor L v.proj) v.proj
    (mem_anchor L _) hv.2 (mem_anchor L _)
  rw [L.self _ _ (mem_anchor L _)] at heq
  unfold matrix
  rw [hm]
  change _ = (((N.g i (anchor N (f v.proj)) (f v.proj) * b v.proj) *
    L.g (anchor L v.proj) j v.proj : Circle) : ℂ) *
    ((L.g j (anchor L v.proj) v.proj : ℂ) * (show ℂ from v.snd))
  simp only [Circle.coe_mul]
  have hcoe := congrArg (fun z : Circle => (z : ℂ)) heq
  simp only [Circle.coe_mul, Circle.coe_one] at hcoe
  rw [← mul_assoc _ _ (show ℂ from v.snd), ← mul_assoc _ _ (show ℂ from v.snd),
    mul_assoc (_ * _) (L.g (anchor L v.proj) j v.proj : ℂ), hcoe, mul_one]


private def realLineMap (b : X → Circle)
    (hb : ∀ i j, ContinuousOn (matrix L (pull N f f.hom.continuous) b i j)
      ((pull N f f.hom.continuous).baseSet i ∩ L.baseSet j)) :
    BundleMap (realAtlas L) (realAtlas N) f where
  fiber p := (ULift.moduleEquiv : ULift.{u} ℂ ≃ₗ[ℝ] ℂ).trans
    ((rotation (b p)).toLinearEquiv.trans ULift.moduleEquiv.symm)
  continuous_total :=
    (complexTotalHomeomorph N).symm.continuous.comp
      ((complexTotalMap_continuous L N f b hb).comp (complexTotalHomeomorph L).continuous)

omit [LinearOrder ι] in
private theorem realLineMap_positive (b : X → Circle) (hb) :
    (realLineMap L N f b hb).preservesOrientation (complexPlaneOrientation L)
      (complexPlaneOrientation N) := by
  intro p
  dsimp only [BundleMap.preservesOrientation]
  let e : ULift.{u} ℂ ≃ₗ[ℝ] ℂ := ULift.moduleEquiv
  let r := (rotation (b p)).toLinearEquiv
  let d : ULift.{u} ℂ ≃ₗ[ℝ] ULift.{u} ℂ := e.trans (r.trans e.symm)
  let D := LinearEquiv.ofBijective (exteriorPower.map 2 d.toLinearMap)
    ⟨exteriorPower.map_injective_field d.injective, exteriorPower.map_surjective d.surjective⟩
  change Module.Ray.map D (basisRay planeBasis.{u}) = basisRay planeBasis.{u}
  have hh : D (exteriorPower.ιMulti ℝ 2 planeBasis.{u}) =
      exteriorPower.ιMulti ℝ 2 planeBasis.{u} := by
    apply exteriorPower.map_injective_field (n := 2) e.injective
    change exteriorPower.map 2 e.toLinearMap
      (exteriorPower.map 2 d.toLinearMap (exteriorPower.ιMulti ℝ 2 planeBasis.{u})) = _
    rw [exteriorPower.map_apply_ιMulti, exteriorPower.map_apply_ιMulti,
      exteriorPower.map_apply_ιMulti]
    have h₁ : e ∘ d ∘ planeBasis.{u} = ⇑(Complex.basisOneI.map r) := by
      funext k
      simp [d, e]
    have h₂ : e ∘ planeBasis.{u} = ⇑Complex.basisOneI := by
      funext k
      simp [e]
    change exteriorPower.ιMulti ℝ 2 (e ∘ d ∘ planeBasis.{u}) =
      exteriorPower.ιMulti ℝ 2 (e ∘ planeBasis.{u})
    rw [h₁, h₂]
    exact wedge_rotation (b p)
  unfold basisRay
  rw [Module.Ray.map_apply]
  apply (ray_eq_iff _ _).2
  rw [hh]

omit [LinearOrder ι] in
private theorem lineChern_pull_of_iso
    (h : Isomorphic ContinuousRegularity L (pull N f f.hom.continuous)) :
    lineChern L = Geo0702.Cohomology.Spec.pullback ℤ f 2 (lineChern N) := by
  obtain ⟨b, hb⟩ := h
  let g := realLineMap L N f b hb
  have hg := realLineMap_positive L N f b hb
  obtain ⟨hs, he⟩ := Geo0702.Thom.naturality ℤ (realAtlas L) (realAtlas N) g
    (by decide : 0 < 2) (complexPlaneOrientation L) (complexPlaneOrientation N) hg _
    (Geo0702.Thom.thomClass_normalized ℤ (realAtlas N) (by decide)
      (complexPlaneOrientation N))
  obtain ⟨_, _, hu⟩ := Geo0702.Thom.thomClass_existsUnique ℤ (realAtlas L)
    (by decide : 0 < 2) (complexPlaneOrientation L)
  have hh := (hu _ hs).trans (hu _ (Geo0702.Thom.thomClass_normalized ℤ (realAtlas L)
    (by decide) (complexPlaneOrientation L))).symm
  rw [hh] at he
  exact he

end Thom

section Quotient

open Specs.Geo0702.Spin.Lines (tensor)
open Specs.Geo0702.Spin.LineBundles
open Specs.Geo0702.Core.Principal Specs.Geo0702.Core.PrincipalGluing
open private continuousLaws fromMatrix matrix_change sameCharts
  unitCover presents_iff realizes_of_transitions from MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.LineBundles

private abbrev LineRep (X : TopCat.{u}) :=
  Specs.Geo0702.Spin.LineBundles.Presentation (ContinuousRegularity (G := Circle) (X := X))

omit [LinearOrder ι] in
private theorem lineChern_iso {κ : Type w} (L : HermitianLine X ι) (N : HermitianLine X κ)
    (h : Isomorphic ContinuousRegularity L N) : lineChern L = lineChern N := by
  have he := lineChern_pull_of_iso L N (𝟙 X) h
  unfold Geo0702.Cohomology.Spec.pullback at he
  let F := P202Specs.CohomologyPairs.ordinaryCohomologyFunctor ℤ ℤ 2
  have hid : F.map (𝟙 X).op = 𝟙 (F.obj (Opposite.op X)) := by
    rw [op_id, F.map_id]
  exact he.trans (congrArg (fun g : F.obj (Opposite.op X) ⟶ F.obj (Opposite.op X) =>
    g (lineChern N)) hid)

private def classChern : Spec.LineClasses X → Class X :=
  Quot.lift (fun L : LineRep X => lineChern L.val) (fun L N h => lineChern_iso L.val N.val h)

omit [LinearOrder ι] in
private theorem classChern_ofLine (L : HermitianLine X ι) :
    classChern (Spec.ofLine L) = lineChern L :=
  (lineChern_iso L (reindex L)
    (sameCharts continuousLaws (anchor L) (fun _ => Set.Subset.rfl) (fun _ _ _ _ _ => rfl)
      L.continuousOn_g)).symm

omit [LinearOrder ι] in
private theorem ofLine_eq {κ : Type w} {L : HermitianLine X ι} {N : HermitianLine X κ}
    (h : Isomorphic ContinuousRegularity L N) : Spec.ofLine L = Spec.ofLine N := by
  obtain ⟨b, hb⟩ := h
  apply Quot.sound
  exact fromMatrix continuousLaws (fun i j => matrix L N b (anchor N i) (anchor L j))
    (fun i j => hb (anchor N i) (anchor L j))
    (fun i k j l x hi hk hj hl => matrix_change L N b
      (anchor N i) (anchor N k) (anchor L j) (anchor L l) x hi hk hj hl)

omit [LinearOrder ι] in
private theorem iso_of_frameChange {T S : Geo0702.LogClass.Spec.Presentation U}
    (h : FrameChange T S) : Isomorphic ContinuousRegularity T.val S.val := by
  obtain ⟨g, hg, he⟩ := h
  have he' (l j : ι) (x : X) (hl : x ∈ T.val.baseSet l) (hj : x ∈ T.val.baseSet j) :=
    he l j x (congrFun T.property l ▸ hl) (congrFun T.property j ▸ hj)
  apply fromMatrix continuousLaws (fun i j x => S.val.g i j x * g j x)
  · intro i j
    rw [T.property, S.property]
    exact ((S.val.continuousOn_g i j).mono (fun x hx => ⟨
      (congrFun S.property i).symm ▸ hx.1, (congrFun S.property j).symm ▸ hx.2⟩)).mul
      ((hg j).mono Set.inter_subset_right)
  · have equal (i : ι) : T.val.baseSet i = S.val.baseSet i :=
      (congrFun T.property i).trans (congrFun S.property i).symm
    intro i k j l x hi hk hj hl
    calc
      _ = S.val.g i l x * (g l x * T.val.g l j x) := by
        rw [← mul_assoc, ← mul_assoc, S.val.comp i k l x hi hk (equal l ▸ hl), mul_assoc]
      _ = _ := by
        rw [he' l j x hl hj, ← mul_assoc, S.val.comp i l j x hi (equal l ▸ hl) (equal j ▸ hj)]

private theorem good_rep [TopologicalSpace.MetrizableSpace X] (hU : GoodCover U)
    (c : Spec.LineClasses X) : ∃ T : Geo0702.LogClass.Spec.Presentation U, Spec.ofLine T.val = c := by
  induction c using Quot.ind with
  | mk L =>
    obtain ⟨P, τ, B, T, A, hL, hA⟩ := Geo0702.LogClass.lineFrames L.val U hU
    let _ := τ
    let D : PrincipalBundle (ULift.{u} Circle) X P :=
      { B with charts := Set.univ, covers := fun x => ⟨(B.covers x).choose, Set.mem_univ _,
        (B.covers x).choose_spec.2⟩ }
    have hp : Presents (reindex L.val) D := by
      obtain ⟨C, hC⟩ := (presents_iff _ _).mp hL
      let C' : Charts _ D := ⟨C.chart, fun _ => Set.mem_univ _, C.baseSet_eq⟩
      exact (presents_iff _ _).mpr ⟨C', hC⟩
    let E : Charts (unitCover (reindex T.val)) D :=
      ⟨fun i : X => A (anchor T.val i), fun _ => Set.mem_univ _, fun i =>
        (hA.1 (anchor T.val i)).trans (congrFun T.property (anchor T.val i)).symm⟩
    have ht : Presents (reindex T.val) D := (presents_iff _ _).mpr ⟨E,
      realizes_of_transitions E (fun i j x hi hj =>
        hA.2 (anchor T.val i) (anchor T.val j) x hi hj)⟩
    let RT : LineRep X := ⟨reindex T.val, (reindex T.val).continuousOn_g⟩
    let RL : LineRep X := ⟨reindex L.val, (reindex L.val).continuousOn_g⟩
    have hIso : Isomorphic ContinuousRegularity RT.val RL.val :=
      ((Geo0702.Spin.LineBundles.topologicalCorrespondence (X := X) (K := ℂ)).2.2
        (B := D) (D := D) (T := RT) (U := RL) ht hp).mpr
        ⟨⟨Homeomorph.refl _, fun _ => rfl, fun _ _ => rfl⟩⟩
    refine ⟨T, (show Spec.ofLine T.val = Spec.ofLine L.val from Quot.sound hIso).trans ?_⟩
    have hr : Isomorphic ContinuousRegularity L.val (reindex L.val) :=
      sameCharts continuousLaws (anchor L.val) (fun _ => Set.Subset.rfl)
        (fun _ _ _ _ _ => rfl) L.val.continuousOn_g
    exact (Quot.sound (r := fun A B : LineRep X => Isomorphic ContinuousRegularity A.val B.val)
      (a := L) (b := RL) hr).symm

open private classMul from MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.LineBundles

omit [LinearOrder ι] in
private theorem classMul_ofLine {κ : Type w} (L : HermitianLine X ι) (N : HermitianLine X κ) :
    classMul continuousLaws (Spec.ofLine L) (Spec.ofLine N) = Spec.ofLine (tensor L N) := by
  symm
  apply ofLine_eq
  exact sameCharts continuousLaws (fun ij : X × X => (anchor L ij.1, anchor N ij.2))
    (fun _ => Set.Subset.rfl) (fun _ _ _ _ _ => rfl) (tensor L N).continuousOn_g

private def tensorPresentation (T S : Geo0702.LogClass.Spec.Presentation U) :
    Geo0702.LogClass.Spec.Presentation U := by
  have mt (i : ι) (x : X) (h : x ∈ U.sets i) : x ∈ T.val.baseSet i :=
    (congrFun T.property i).symm ▸ h
  have ms (i : ι) (x : X) (h : x ∈ U.sets i) : x ∈ S.val.baseSet i :=
    (congrFun S.property i).symm ▸ h
  refine ⟨⟨U.sets, U.isOpen, U.covers, fun i j x => T.val.g i j x * S.val.g i j x,
    ?_, ?_, ?_⟩, rfl⟩
  · intro i j
    exact ((T.val.continuousOn_g i j).mono (fun x h => ⟨mt i x h.1, mt j x h.2⟩)).mul
      ((S.val.continuousOn_g i j).mono (fun x h => ⟨ms i x h.1, ms j x h.2⟩))
  · intro i x hi
    rw [T.val.self i x (mt i x hi), S.val.self i x (ms i x hi), mul_one]
  · intro i j k x hi hj hk
    rw [mul_mul_mul_comm, T.val.comp i j k x (mt i x hi) (mt j x hj) (mt k x hk),
      S.val.comp i j k x (ms i x hi) (ms j x hj) (ms k x hk)]

omit [LinearOrder ι] in
private theorem tensorPresentation_equiv (T S : Geo0702.LogClass.Spec.Presentation U) :
    Spec.ofLine (tensor T.val S.val) = Spec.ofLine (tensorPresentation T S).val := by
  apply ofLine_eq
  apply sameCharts continuousLaws (fun i : ι => (i, i)) _ _ (tensor T.val S.val).continuousOn_g
  · intro i x hx
    exact ⟨(congrFun T.property i).symm ▸ hx, (congrFun S.property i).symm ▸ hx⟩
  · intros
    rfl

private theorem classChern_tensor [TopologicalSpace.MetrizableSpace X] [LocallyPathConnectedSpace X]
    (hU : GoodCover U) {J K : Type u} (L : HermitianLine X J) (N : HermitianLine X K) :
    classChern (Spec.ofLine (tensor L N)) = classChern (Spec.ofLine L) + classChern (Spec.ofLine N) := by
  obtain ⟨T, ht⟩ := good_rep hU (Spec.ofLine L)
  obtain ⟨S, hs⟩ := good_rep hU (Spec.ofLine N)
  rw [← classMul_ofLine, ← ht, ← hs, classMul_ofLine, tensorPresentation_equiv]
  simp only [classChern_ofLine]
  rw [lineChern_eq T.val (hasThom hU T), lineChern_eq S.val (hasThom hU S),
    lineChern_eq (tensorPresentation T S).val (hasThom hU (tensorPresentation T S))]
  exact Geo0702.ChernNormalization.tensor hU (fun _ _ _ _ _ => rfl) _ _ _

theorem classification : Spec.classificationType.{u,v} := by
  intro X _ _ hcover
  obtain ⟨ι, hι, U, hU, hfin⟩ := hcover
  obtain ⟨ρ, hρ⟩ := PartitionOfUnity.exists_isSubordinate_of_locallyFinite
    (s := Set.univ) isClosed_univ U.sets U.isOpen hfin
    (fun x _ => Set.mem_iUnion.mpr (U.covers x))
  refine ⟨classChern, ⟨⟨?_, ?_⟩, ?_, fun L N => classChern_tensor hU L N⟩⟩
  · intro c d h
    obtain ⟨T, rfl⟩ := good_rep hU c
    obtain ⟨S, rfl⟩ := good_rep hU d
    rw [classChern_ofLine, classChern_ofLine, lineChern_eq T.val (hasThom hU T),
      lineChern_eq S.val (hasThom hU S)] at h
    exact ofLine_eq (iso_of_frameChange
      (same_cover_injective hU ρ hρ (hasThom hU T) (hasThom hU S) h))
  · intro c
    obtain ⟨T, hT, hc⟩ := same_cover_surjective hU ρ hρ c
    exact ⟨Spec.ofLine T.val, (classChern_ofLine T.val).trans ((lineChern_eq T.val hT).trans hc)⟩
  · intro J _ V hV T hT
    rw [classChern_ofLine, lineChern_eq T.val hT]

private theorem eq_classChern [TopologicalSpace.MetrizableSpace X] (hU : GoodCover U)
    {c : Spec.LineClasses X → Class X} (hc : Spec.IsClassification.{u,v} c) :
    c = classChern := by
  funext d
  obtain ⟨T, rfl⟩ := good_rep hU d
  rw [hc.thom hU T (hasThom hU T), classChern_ofLine, lineChern_eq T.val (hasThom hU T)]

theorem naturality : Spec.naturalityType.{u,v,w} := by
  intro X Y cX cY _ _ hX hY hcX hcY f J L
  obtain ⟨ι, _, U, hU, _⟩ := hX
  obtain ⟨κ, _, V, hV, _⟩ := hY
  rw [eq_classChern hU hcX, eq_classChern hV hcY, classChern_ofLine, classChern_ofLine]
  apply lineChern_pull_of_iso
  exact sameCharts continuousLaws id (fun _ => Set.Subset.rfl) (fun _ _ _ _ _ => rfl)
    (pull L f f.hom.continuous).continuousOn_g

end Quotient

end Geo0702.CircleBundles
