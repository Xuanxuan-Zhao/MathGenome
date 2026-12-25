import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_RootIndex
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_AnalyticInverse
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_C01_06
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_RealInstance
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Polynomial.CauchyBound
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Order.Lattice

namespace JointGeometry.GEO13_RootIndex

open Polynomial JointGeometry.OrderedRing Filter Set
open Specs.JointGeometry.GEO13_RootIndex
open scoped Topology NNReal

/-- View a polynomial in parameter-then-root coordinates as a univariate
polynomial over the parameter polynomial ring. -/
noncomputable def familyOfPolynomial {n : ℕ} : MvPolynomial (Fin (n + 1)) ℝ ≃ₐ[ℝ] Family n :=
  (MvPolynomial.renameEquiv ℝ (finRotate (n + 1))).trans (MvPolynomial.finSuccEquiv ℝ n)

theorem eval_familyOfPolynomial {n : ℕ} (p : MvPolynomial (Fin (n + 1)) ℝ)
    (x : Fin n → ℝ) (z : ℝ) :
    (specialize (familyOfPolynomial p) x).eval z = MvPolynomial.eval (Fin.snoc x z) p := by
  change ((MvPolynomial.finSuccEquiv ℝ n (MvPolynomial.rename (finRotate (n + 1)) p)).map
    (MvPolynomial.eval x)).eval z = _
  rw [← MvPolynomial.eval_eq_eval_mv_eval', MvPolynomial.eval_rename, Fin.snoc_eq_cons_rotate]
  rfl

private theorem specialize_ne_zero {n : ℕ} {P : Family n} {U : Set (Fin n → ℝ)}
    {d : ℕ} (hd : 0 < d) (hP : degreeOn P U d) {x : Fin n → ℝ} (hx : x ∈ U) :
    specialize P x ≠ 0 := by
  intro hz
  have h := hP x hx
  rw [hz, natDegree_zero] at h
  omega

private theorem mem_realRoots {n : ℕ} {P : Family n} {x : Fin n → ℝ} {z : ℝ}
    (hne : specialize P x ≠ 0) :
    z ∈ realRoots P x ↔ (specialize P x).IsRoot z := by
  classical
  exact Multiset.mem_toFinset.trans (Polynomial.mem_roots hne)

private noncomputable def jointPolynomial {n : ℕ} (P : Family n) :
    MvPolynomial (Fin (n + 1)) ℝ :=
  P.eval₂ (MvPolynomial.rename Fin.castSucc).toRingHom (MvPolynomial.X (Fin.last n))

private theorem eval_jointPolynomial {n : ℕ} (P : Family n) (w : Fin (n + 1) → ℝ) :
    MvPolynomial.eval w (jointPolynomial P) =
      (specialize P (w ∘ Fin.castSucc)).eval (w (Fin.last n)) := by
  simp [jointPolynomial, specialize, Polynomial.eval_map, Polynomial.eval₂_eq_sum,
    Polynomial.sum, MvPolynomial.eval_rename]

private noncomputable def rootFormula {n : ℕ} (P : Family n) : Formula ℝ (n + 1) :=
  .atom .zero (Classical.choose (Term.toPolynomial_surjective (jointPolynomial P)))

private theorem realize_rootFormula {n : ℕ} (P : Family n) (w : Fin (n + 1) → ℝ) :
    (rootFormula P).realize (RingHom.id ℝ) w ↔
      (specialize P (w ∘ Fin.castSucc)).IsRoot (w (Fin.last n)) := by
  change (Classical.choose (Term.toPolynomial_surjective (jointPolynomial P))).eval
    (RingHom.id ℝ) w = 0 ↔ _
  rw [← Term.eval_toPolynomial, Classical.choose_spec (Term.toPolynomial_surjective
    (jointPolynomial P)), MvPolynomial.eval₂_id, eval_jointPolynomial, Polynomial.IsRoot]

/-- The formula tests for a strictly increasing chain of at least `k` smaller roots. -/
private def atLeastBelow {n : ℕ} (r : Formula ℝ (n + 1)) : ℕ → Formula ℝ (n + 1)
  | 0 => .verum
  | k + 1 =>
    let latest : Fin (n + 1) → Fin (n + 2) :=
      Fin.snoc (Fin.castSucc ∘ Fin.castSucc) (Fin.last (n + 1))
    .ex (.conj (.atom .negative (.add (.var (Fin.last (n + 1)))
      (.neg (.var (Fin.castSucc (Fin.last n))))))
      (.conj (r.rename latest) ((atLeastBelow r k).rename latest)))

private theorem card_below_succ {S : Finset ℝ} {k : ℕ} {z : ℝ} :
    k + 1 ≤ (S.filter (· < z)).card ↔
      ∃ t ∈ S, t < z ∧ k ≤ (S.filter (· < t)).card := by
  classical
  constructor
  · intro h
    let T := S.filter (· < z)
    have hT : T.Nonempty := Finset.card_pos.mp (by dsimp [T]; omega)
    let t := T.max' hT
    have ht : t ∈ T := T.max'_mem hT
    have htz := Finset.mem_filter.mp ht
    have heq : S.filter (· < t) = T.erase t := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_erase, T]
      constructor
      · rintro ⟨hy, hyt⟩
        exact ⟨hyt.ne, hy, hyt.trans htz.2⟩
      · rintro ⟨hne, hy, hyz⟩
        exact ⟨hy, lt_of_le_of_ne (T.le_max' y (Finset.mem_filter.mpr ⟨hy, hyz⟩)) hne⟩
    refine ⟨t, htz.1, htz.2, ?_⟩
    rw [heq]
    have hc := Finset.card_erase_add_one ht
    change k + 1 ≤ T.card at h
    omega
  · rintro ⟨t, ht, htz, hk⟩
    have hsub : S.filter (· < t) ⊂ S.filter (· < z) :=
      Finset.ssubset_iff_subset_ne.mpr ⟨fun y hy => by
        obtain ⟨hyS, hyt⟩ := Finset.mem_filter.mp hy
        exact Finset.mem_filter.mpr ⟨hyS, hyt.trans htz⟩, fun heq => by
        have := Finset.mem_filter.mp (heq.symm ▸ Finset.mem_filter.mpr ⟨ht, htz⟩)
        exact (lt_irrefl t) this.2⟩
    have := Finset.card_lt_card hsub
    omega

private theorem realize_atLeastBelow {n : ℕ} (P : Family n) {x : Fin n → ℝ}
    (hne : specialize P x ≠ 0) (k : ℕ) (z : ℝ) :
    (atLeastBelow (rootFormula P) k).realize (RingHom.id ℝ) (Fin.snoc x z) ↔
      k ≤ rootIndex P x z := by
  induction k generalizing z with
  | zero => change True ↔ 0 ≤ _; simp
  | succ k ih =>
    let latest : Fin (n + 1) → Fin (n + 2) :=
      Fin.snoc (Fin.castSucc ∘ Fin.castSucc) (Fin.last (n + 1))
    change (∃ t : ℝ, ((Fin.snoc (α := fun _ => ℝ) (Fin.snoc x z) t) (Fin.last (n + 1)) +
      -(Fin.snoc (α := fun _ => ℝ) (Fin.snoc x z) t) (Fin.castSucc (Fin.last n)) < 0) ∧
      ((rootFormula P).rename latest).realize (RingHom.id ℝ) (Fin.snoc (Fin.snoc x z) t) ∧
      ((atLeastBelow (rootFormula P) k).rename latest).realize (RingHom.id ℝ)
        (Fin.snoc (Fin.snoc x z) t)) ↔ _
    simp only [Fin.snoc_last, Fin.snoc_castSucc]
    unfold rootIndex
    rw [card_below_succ]
    apply exists_congr
    intro t
    have heq : Fin.snoc (Fin.snoc x z) t ∘ latest = Fin.snoc x t := by
      funext j
      refine Fin.lastCases ?_ (fun i => ?_) j <;> simp [latest, Function.comp_def]
    rw [Formula.realize_rename, Formula.realize_rename, heq, realize_rootFormula, ih]
    simp only [Fin.snoc_last, Fin.snoc_comp_castSucc, ← mem_realRoots hne, ← sub_eq_add_neg,
      sub_lt_zero, rootIndex]
    tauto

theorem indexedRootGraphSemialgebraic : IndexedRootGraphSemialgebraic := by
  intro n P U d hU hd hdeg k
  obtain ⟨δ, _, hδ⟩ := hU
  let r := rootFormula P
  let φ := (δ.rename Fin.castSucc).conj (r.conj
    ((atLeastBelow r k).conj (.neg (atLeastBelow r (k + 1)))))
  let ι := RingHom.id ℝ
  have hφ : IsSemialgebraicOver ι (Specs.JointGeometry.GEO13_C01_06.locus ι φ) := by
    have h := JointGeometry.GEO13_C01_06.uniformSemialgebraic
      (JointGeometry.GEO13_C01_06.projections φ (Function.Embedding.refl _)) ι
    have heq : (fun x : Fin (n + 1) → ℝ =>
        x ∘ (Function.Embedding.refl (Fin (n + 1)))) = id := by
      rfl
    rw [heq, Set.image_id] at h
    exact h
  suffices heq : indexedRootGraph P U k = Specs.JointGeometry.GEO13_C01_06.locus ι φ by
    rw [heq]
    exact hφ
  ext w
  let x := w ∘ Fin.castSucc
  let z := w (Fin.last n)
  have hw : Fin.snoc x z = w := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [x, z]
  change (x ∈ U ∧ (specialize P x).IsRoot z ∧ rootIndex P x z = k) ↔ φ.realize ι w
  change _ ↔ (δ.rename Fin.castSucc).realize ι w ∧ r.realize ι w ∧
    (atLeastBelow r k).realize ι w ∧ ¬ (atLeastBelow r (k + 1)).realize ι w
  change _ ↔ (δ.rename Fin.castSucc).realize ι w ∧ (rootFormula P).realize ι w ∧ _
  rw [Formula.realize_rename, ← hδ, realize_rootFormula]
  refine and_congr_right fun hx => and_congr_right fun _ => ?_
  have hne := specialize_ne_zero hd hdeg hx
  rw [← hw, realize_atLeastBelow P hne, realize_atLeastBelow P hne]
  omega


private theorem analytic_eval_family {n : ℕ} (P : Family n) :
    AnalyticOnNhd ℝ (fun w : (Fin n → ℝ) × ℝ => (specialize P w.1).eval w.2) univ := by
  intro w _
  have hi (i : Fin (n + 1)) :
      AnalyticAt ℝ (fun v : (Fin n → ℝ) × ℝ =>
        Fin.snoc (α := fun _ => ℝ) v.1 v.2 i) w := by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa only [Fin.snoc_last] using (analyticAt_snd :
        AnalyticAt ℝ (Prod.snd : (Fin n → ℝ) × ℝ → ℝ) w)
    · simp only [Fin.snoc_castSucc]
      exact ((ContinuousLinearMap.proj j).comp
        (ContinuousLinearMap.fst ℝ (Fin n → ℝ) ℝ)).analyticAt w
  have h := AnalyticAt.aeval_mvPolynomial hi (jointPolynomial P)
  convert h using 1
  funext v
  change _ = MvPolynomial.eval (Fin.snoc v.1 v.2) (jointPolynomial P)
  rw [eval_jointPolynomial, Fin.snoc_comp_castSucc, Fin.snoc_last]

private theorem simpleRootBranch {n : ℕ} (P : Family n) {a : Fin n → ℝ} {b : ℝ}
    (hb : (specialize P a).IsRoot b) (hs : (specialize P a).derivative.eval b ≠ 0) :
    ∃ (W : Set ℝ) (g : (Fin n → ℝ) → ℝ),
      IsOpen W ∧ b ∈ W ∧ g a = b ∧ ContinuousAt g a ∧
      ∀ᶠ x in 𝓝 a, g x ∈ W ∧ ∀ y ∈ W, (specialize P x).IsRoot y ↔ y = g x := by
  let B : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 _ hs)
  have hder : HasFDerivAt (fun y => (specialize P a).eval y) (B : ℝ →L[ℝ] ℝ) b := by
    have heq : (B : ℝ →L[ℝ] ℝ) =
        ContinuousLinearMap.toSpanSingleton ℝ ((specialize P a).derivative.eval b) := by
      ext
      simp [B]
    rw [heq]
    exact ((specialize P a).hasDerivAt b).hasFDerivAt
  obtain ⟨V, W, g, hV, hW, ha, hbW, _, hga, hg, hmaps, huniq⟩ :=
    JointGeometry.analyticImplicit (U := univ) isOpen_univ (mem_univ (a, b))
      (analytic_eval_family P) hb hder
  refine ⟨W, g, hW, hbW, hga, (hg a ha).continuousAt, ?_⟩
  filter_upwards [hV.mem_nhds ha] with x hx
  exact ⟨hmaps hx, huniq x hx⟩

private theorem eventually_bounded_roots {n : ℕ} (P : Family n) {U : Set (Fin n → ℝ)}
    {d : ℕ} (hd : 0 < d) (hP : degreeOn P U d) (hU : IsOpen U) {a : Fin n → ℝ}
    (ha : a ∈ U) :
    ∃ M : ℝ, ∀ᶠ x in 𝓝 a, ∀ z : ℝ, (specialize P x).IsRoot z → z ∈ Icc (-M) M := by
  let B (x : Fin n → ℝ) : ℝ≥0 :=
    (Finset.range d).sup (fun j => ‖MvPolynomial.eval x (P.coeff j)‖₊) /
      ‖MvPolynomial.eval x (P.coeff d)‖₊ + 1
  have hlead {x : Fin n → ℝ} (hx : x ∈ U) :
      (specialize P x).leadingCoeff = MvPolynomial.eval x (P.coeff d) := by
    rw [← Polynomial.coeff_natDegree, hP x hx, specialize, Polynomial.coeff_map]
  have hden : ‖MvPolynomial.eval a (P.coeff d)‖₊ ≠ 0 := by
    rw [← hlead ha, nnnorm_ne_zero_iff]
    exact Polynomial.leadingCoeff_ne_zero.mpr (specialize_ne_zero hd hP ha)
  have hcoeff (j : ℕ) : ContinuousAt (fun x => ‖MvPolynomial.eval x (P.coeff j)‖₊) a :=
    (MvPolynomial.continuous_eval (p := P.coeff j)).continuousAt.nnnorm
  have hsup : ContinuousAt
      (fun x => (Finset.range d).sup (fun j => ‖MvPolynomial.eval x (P.coeff j)‖₊)) a :=
    ContinuousAt.finset_sup_apply fun j _ => hcoeff j
  have hc : ContinuousAt B a := (hsup.div (hcoeff d) hden).add continuousAt_const
  have hc' : ContinuousAt (fun _ : Fin n → ℝ => B a + 1) a := continuousAt_const
  have hbound : ∀ᶠ x in 𝓝 a, B x < B a + 1 :=
    hc.eventually_lt hc' (lt_add_of_pos_right _ zero_lt_one)
  refine ⟨(B a + 1 : ℝ≥0), ?_⟩
  filter_upwards [hU.mem_nhds ha, hbound] with x hx hxB z hz
  have hcauchy : (specialize P x).cauchyBound = B x := by
    rw [Polynomial.cauchyBound, hP x hx, hlead hx]
    simp only [specialize, Polynomial.coeff_map, B]
  have hb := (hz.norm_lt_cauchyBound (specialize_ne_zero hd hP hx)).trans_le
    (hcauchy.symm ▸ hxB.le : (specialize P x).cauchyBound ≤ B a + 1)
  exact abs_le.mp (show |z| ≤ ((B a + 1 : ℝ≥0) : ℝ) from hb.le)

/-- Each root at the base point has a separate implicit branch. Compactness
and the local Cauchy bound ensure that these branches exhaust the roots. -/
private theorem localBranches {n : ℕ} (P : Family n) {U : Set (Fin n → ℝ)} {d : ℕ}
    (hU : IsOpen U) (hd : 0 < d) (hdeg : degreeOn P U d) (hs : simpleOn P U)
    {a : Fin n → ℝ} (ha : a ∈ U) :
    ∃ (g : realRoots P a → (Fin n → ℝ) → ℝ) (W : realRoots P a → Set ℝ),
      (∀ r, IsOpen (W r) ∧ (r : ℝ) ∈ W r) ∧
      ∀ᶠ x in 𝓝 a,
        StrictMono (fun r => g r x) ∧
        (∀ z, z ∈ realRoots P x ↔ ∃ r, g r x = z) ∧
        ∀ r, ∀ y ∈ W r, (specialize P x).IsRoot y ↔ y = g r x := by
  classical
  have hbranch (r : realRoots P a) := simpleRootBranch P
    ((mem_realRoots (specialize_ne_zero hd hdeg ha)).mp r.property)
    (hs a ha r ((mem_realRoots (specialize_ne_zero hd hdeg ha)).mp r.property))
  choose W g hW hr hcenter hcont hloc using hbranch
  refine ⟨g, W, fun r => ⟨hW r, hr r⟩, ?_⟩
  have hmono : ∀ᶠ x in 𝓝 a, StrictMono (fun r => g r x) := by
    apply eventually_all.mpr
    intro r
    apply eventually_all.mpr
    intro s
    by_cases hrs : r < s
    · have he := (hcont r).eventually_lt (hcont s) (by
        rw [hcenter, hcenter]
        exact hrs)
      exact he.mono fun _ hh _ => hh
    · exact Eventually.of_forall fun _ h => (hrs h).elim
  obtain ⟨M, hM⟩ := eventually_bounded_roots P hd hdeg hU ha
  have hcover : ∀ᶠ x in 𝓝 a, ∀ y ∈ Icc (-M) M,
      (specialize P x).IsRoot y → ∃ r, y ∈ W r := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro y _
    by_cases hy : (specialize P a).IsRoot y
    · let r : realRoots P a := ⟨y, (mem_realRoots (specialize_ne_zero hd hdeg ha)).mpr hy⟩
      have he : ∀ᶠ p : (Fin n → ℝ) × ℝ in 𝓝 (a, y), p.2 ∈ W r := continuous_snd.continuousAt (x := (a, y))
        (hW r |>.mem_nhds (hr r))
      exact he.mono fun _ hh _ => ⟨r, hh⟩
    · have hcontinuous : ContinuousAt (fun p : (Fin n → ℝ) × ℝ =>
          (specialize P p.1).eval p.2) (a, y) :=
        (analytic_eval_family P _ (mem_univ _)).continuousAt
      have he : ∀ᶠ p : (Fin n → ℝ) × ℝ in 𝓝 (a, y),
          (specialize P p.1).eval p.2 ≠ 0 := hcontinuous (isOpen_ne.mem_nhds hy)
      exact he.mono fun _ hh hzero => (hh hzero).elim
  filter_upwards [hU.mem_nhds ha, eventually_all.mpr hloc, hmono, hM, hcover] with
    x hx hlocal hstrict hbounded hcovered
  refine ⟨hstrict, ?_, fun r => (hlocal r).2⟩
  intro z
  rw [mem_realRoots (specialize_ne_zero hd hdeg hx)]
  constructor
  · intro hz
    obtain ⟨r, hrz⟩ := hcovered z (hbounded z hz) hz
    exact ⟨r, ((hlocal r).2 z hrz).mp hz |>.symm⟩
  · rintro ⟨r, rfl⟩
    exact ((hlocal r).2 _ (hlocal r).1).mpr rfl

theorem realRootCountLocallyConstant : RealRootCountLocallyConstant := by
  classical
  intro n P U d hU hd hdeg hs a ha
  obtain ⟨g, _, _, he⟩ := localBranches P hU hd hdeg hs ha
  filter_upwards [he] with x hx
  have hcard : (Finset.univ : Finset (realRoots P a)).card = (realRoots P x).card := by
    apply Finset.card_bij (fun r _ => g r x)
    · exact fun r _ => (hx.2.1 _).mpr ⟨r, rfl⟩
    · exact fun _ _ _ _ h => hx.1.injective h
    · intro z hz
      obtain ⟨r, hr⟩ := (hx.2.1 z).mp hz
      exact ⟨r, Finset.mem_univ _, hr⟩
  simpa using hcard.symm

theorem continuousBranchIndexLocallyConstant : ContinuousBranchIndexLocallyConstant := by
  classical
  intro n P U d hU hd hdeg hs f hf hroot a
  obtain ⟨g, W, hW, he⟩ := localBranches P hU hd hdeg hs a.property
  let r : realRoots P a.val :=
    ⟨f a, (mem_realRoots (specialize_ne_zero hd hdeg a.property)).mpr (hroot a)⟩
  have hfu : ∀ᶠ x in 𝓝 a, f x ∈ W r :=
    hf.continuousAt ((hW r).1.mem_nhds (hW r).2)
  have hnear := continuous_subtype_val.continuousAt (x := a) he
  filter_upwards [hfu, hnear] with x hfx hx
  have hmatch : f x = g r x.val := (hx.2.2 r (f x) hfx).mp (hroot x)
  have hcard : ((Finset.univ : Finset (realRoots P a.val)).filter (· < r)).card =
      ((realRoots P x.val).filter (· < f x)).card := by
    apply Finset.card_bij (fun s _ => g s x.val)
    · intro s hs
      have hsr : s < r := (Finset.mem_filter.mp hs).2
      exact Finset.mem_filter.mpr ⟨(hx.2.1 _).mpr ⟨s, rfl⟩, hmatch ▸ hx.1 hsr⟩
    · exact fun _ _ _ _ h => hx.1.injective h
    · intro z hz
      obtain ⟨hzR, hzf⟩ := Finset.mem_filter.mp hz
      obtain ⟨s, hsz⟩ := (hx.2.1 z).mp hzR
      have hs : s < r := hx.1.lt_iff_lt.mp (hsz.symm ▸ hmatch ▸ hzf)
      exact ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩, hsz⟩
  have hbase : ((Finset.univ : Finset (realRoots P a.val)).filter (· < r)).card =
      ((realRoots P a.val).filter (· < f a)).card := by
    apply Finset.card_bij (fun s _ => s.val)
    · intro s hs
      exact Finset.mem_filter.mpr ⟨s.property, (Finset.mem_filter.mp hs).2⟩
    · exact fun _ _ _ _ h => Subtype.ext h
    · intro z hz
      obtain ⟨hzR, hzf⟩ := Finset.mem_filter.mp hz
      exact ⟨⟨z, hzR⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzf⟩, rfl⟩
  exact hcard.symm.trans hbase

end JointGeometry.GEO13_RootIndex
