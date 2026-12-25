import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_ComplexBranches
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_SquarefreeBranch
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch21.SimpleRootBranches
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch20.PunctureCompletion
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Module.Connected

noncomputable section
open Set Polynomial Topology Filter
open D12Complex D12Complex.Surfaces D12Complex.SimpleRootBranches
open D12Complex.Ch20 D12Complex.Ch20.PuncturedDiskLoops
open D12Complex.Ch20.PunctureCompletion
open JointGeometry.ComplexBranches

namespace JointGeometry

private abbrev diskSet (ρ : ℝ) : Set ℂ := {z | 0 < ‖z‖ ∧ ‖z‖ < ρ}

private lemma diskOpen (ρ : ℝ) : IsOpen (diskSet ρ) :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

private lemma eval_parameter {K : Type} [CommRing K] (i : ℝ →+* K)
    (b : MvPolynomial (Fin 1) ℝ) (t : K) :
    MvPolynomial.eval₂Hom i (fun _ => t) b =
      ((MvPolynomial.uniqueAlgEquiv ℝ (Fin 1)) b).eval₂ i t :=
  (MvPolynomial.eval₂_const_uniqueAlgEquiv (f := b) (φ := i) (a := t)).symm

private lemma exceptional_radius (b : MvPolynomial (Fin 1) ℝ) (hb : b ≠ 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ, 0 < ρ ∧ ρ < ε ∧ ∀ z : Disk ρ, MvPolynomial.eval₂Hom
      Complex.ofRealHom (fun _ => (z : ℂ)) b ≠ 0 := by
  let B : Polynomial ℂ := ((MvPolynomial.uniqueAlgEquiv ℝ (Fin 1)) b).map Complex.ofRealHom
  have hB : B ≠ 0 := by
    apply (Polynomial.map_ne_zero_iff Complex.ofReal_injective).2
    exact fun h => hb ((MvPolynomial.uniqueAlgEquiv ℝ (Fin 1)).injective (h.trans (map_zero _).symm))
  let F : Set ℂ := (↑B.roots.toFinset : Set ℂ) \ {0}
  have hF : IsClosed F := (B.roots.toFinset.finite_toSet.sdiff).isClosed
  have h0 : (0 : ℂ) ∈ Fᶜ := by simp [F]
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hF.isOpen_compl 0 h0
  refine ⟨min r (ε / 2), lt_min hr (half_pos hε), (min_le_right ..).trans_lt (half_lt_self hε), ?_⟩
  intro z hz
  have he : B.eval (z : ℂ) = 0 := by
    rw [eval_parameter] at hz
    simpa only [B, Polynomial.eval_map] using hz
  have hzF : (z : ℂ) ∈ F :=
    ⟨by simpa only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hB, Polynomial.IsRoot] using he,
      norm_pos_iff.mp z.property.1⟩
  have hball : (z : ℂ) ∈ Metric.ball 0 r := by
    rw [Metric.mem_ball, dist_zero_right]
    exact z.property.2.trans_le (min_le_left ..)
  exact hsub hball hzF

private lemma positive_degree (P : Equation) (hP : P ≠ 0) {ε : ℝ} (hε : 0 < ε)
    (f : ℝ → ℝ) (hf : ∀ t ∈ Ioo 0 ε, (specialize (RingHom.id ℝ) t P).eval (f t) = 0) :
    0 < P.natDegree := by
  by_contra! hn
  have hC := Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hn)
  let b := P.coeff 0
  have hb : b ≠ 0 := fun h => hP (by simpa [b, h] using hC)
  let B := (MvPolynomial.uniqueAlgEquiv ℝ (Fin 1)) b
  have hB : B ≠ 0 := fun h =>
    hb ((MvPolynomial.uniqueAlgEquiv ℝ (Fin 1)).injective (h.trans (map_zero _).symm))
  have hfin : (Ioo (0 : ℝ) ε).Finite := by
    refine B.roots.toFinset.finite_toSet.subset ?_
    intro t ht
    have he := hf t ht
    rw [hC, specialize, Polynomial.map_C, Polynomial.eval_C, eval_parameter, Polynomial.eval₂_id] at he
    simpa only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hB, Polynomial.IsRoot] using he
  exact (Set.Ioo_infinite hε) hfin

private lemma specialize_real (P : Equation) (t : ℝ) :
    specialize Complex.ofRealHom (t : ℂ) P =
      (specialize (RingHom.id ℝ) t P).map Complex.ofRealHom := by
  ext j
  simp only [specialize, Polynomial.coeff_map, eval_parameter, Polynomial.eval₂_id]
  exact (Polynomial.hom_eval₂ (f := RingHom.id ℝ) (g := Complex.ofRealHom) _ _).symm

private def parameterCoeff (Q : Equation) (j : ℕ) (z : ℂ) : ℂ :=
  (specialize Complex.ofRealHom z Q).coeff j

private lemma parameterCoeff_holomorphic (Q : Equation) (j : ℕ) {U : Set ℂ} (hU : IsOpen U) :
    HolomorphicOn U (parameterCoeff Q j) := by
  refine ⟨hU, fun z _ => ?_⟩
  change DifferentiableAt ℂ (fun z => (specialize Complex.ofRealHom z Q).coeff j) z
  simp only [specialize, Polynomial.coeff_map, eval_parameter, Polynomial.eval₂_eq_eval_map]
  exact Polynomial.differentiableAt _

private lemma family_eq (Q : Equation) {z : ℂ}
    (hz : (specialize Complex.ofRealHom z Q).natDegree = Q.natDegree) :
    familyPolynomial Q.natDegree (parameterCoeff Q) z = specialize Complex.ofRealHom z Q := by
  simpa only [familyPolynomial, parameterCoeff, hz] using
    (Polynomial.as_sum_range (specialize Complex.ofRealHom z Q)).symm

private def rootsEquiv (p : Polynomial ℂ) (hp : p ≠ 0) :
    {z : ℂ // p.eval z = 0} ≃ (↑p.roots.toFinset : Type) :=
  Equiv.subtypeEquivRight (fun _ => by
    simp only [Multiset.mem_toFinset, Polynomial.mem_roots hp, Polynomial.IsRoot])

private def rootEnumeration (p : Polynomial ℂ) (hp : p ≠ 0) (hs : p.Separable) :
    Fin p.natDegree ≃ {z : ℂ // p.eval z = 0} :=
  (Fintype.equivFinOfCardEq (by
    rw [Fintype.card_coe, Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hs)]
    exact (IsAlgClosed.splits p).natDegree_eq_card_roots.symm)).symm.trans (rootsEquiv p hp).symm

private theorem root_branches {Q : Equation} {ρ : ℝ} (hQ : 0 < Q.natDegree)
    (hregular : ∀ t : Disk ρ,
      (specialize Complex.ofRealHom (t : ℂ) Q).natDegree = Q.natDegree ∧
      (specialize Complex.ofRealHom (t : ℂ) Q).Separable) (a : Disk ρ) :
    ∃ (r : ℝ) (g : Fin Q.natDegree → ℂ → ℂ) (V : Fin Q.natDegree → Set ℂ),
      0 < r ∧ Metric.ball (a : ℂ) r ⊆ diskSet ρ ∧
      (∀ i, IsOpen (V i) ∧ HolomorphicOn (Metric.ball (a : ℂ) r) (g i) ∧
        MapsTo (g i) (Metric.ball (a : ℂ) r) (V i)) ∧
      Pairwise (fun i j => Disjoint (V i) (V j)) ∧
      (∀ z ∈ Metric.ball (a : ℂ) r, ∀ i, ∀ w ∈ V i,
        (specialize Complex.ofRealHom z Q).eval w = 0 ↔ w = g i z) ∧
      (∀ z ∈ Metric.ball (a : ℂ) r, ∀ w : ℂ,
        (specialize Complex.ofRealHom z Q).eval w = 0 ↔ ∃ i, w = g i z) := by
  let p := specialize Complex.ofRealHom (a : ℂ) Q
  have hpdeg : p.natDegree = Q.natDegree := (hregular a).1
  have hp : p ≠ 0 := fun hh => by
    have hd : 0 < p.natDegree := hpdeg.symm ▸ hQ
    simp [hh] at hd
  let e : Fin Q.natDegree ≃ {z : ℂ // p.eval z = 0} :=
    (finCongr hpdeg.symm).trans (rootEnumeration p hp (hregular a).2)
  let b : Fin Q.natDegree → ℂ := fun i => (e i).val
  have hlead : parameterCoeff Q Q.natDegree (a : ℂ) ≠ 0 := by
    change p.coeff Q.natDegree ≠ 0
    rw [← hpdeg, ← Polynomial.leadingCoeff]
    exact Polynomial.leadingCoeff_ne_zero.mpr hp
  obtain ⟨r, g, V, hr, hU, hV, hd, hg, hlocal, hall⟩ :=
    all_simple_root_branches Q.natDegree (parameterCoeff Q) (diskSet ρ) (a : ℂ) b hQ
      (diskOpen ρ) a.property (fun j _ => parameterCoeff_holomorphic Q j (diskOpen ρ))
      hlead (fun _ _ heq => e.injective (Subtype.ext heq))
      (fun j => (family_eq Q hpdeg).symm ▸ (e j).property)
  have hfamily (z : ℂ) (hz : z ∈ Metric.ball (a : ℂ) r) :=
    family_eq Q (hregular ⟨z, hU hz⟩).1
  refine ⟨r, g, V, hr, hU, fun i => ⟨(hV i).1, (hg i).1, (hg i).2.2⟩, hd, ?_, ?_⟩
  · intro z hz
    rw [← hfamily z hz]
    exact hlocal z hz
  · intro z hz
    rw [← hfamily z hz]
    exact (hall z hz).2.2

private lemma projection_continuous {Q : Equation} {ρ : ℝ} :
    Continuous (projection (Q := Q) (ρ := ρ)) :=
  continuous_fst.comp continuous_subtype_val

private lemma first_continuous {Q : Equation} {ρ : ℝ} :
    Continuous (fun x : RootLocus Q ρ => (projection x : ℂ)) :=
  continuous_subtype_val.comp projection_continuous

private lemma second_continuous {Q : Equation} {ρ : ℝ} :
    Continuous (fun x : RootLocus Q ρ => x.val.2) :=
  continuous_snd.comp continuous_subtype_val

/-- On the open set cut out by a parameter disk and a root neighborhood,
the projection is a chart with inverse given by the holomorphic graph. -/
private theorem graph_chart {Q : Equation} {ρ : ℝ} {U V : Set ℂ}
    (hU : IsDomain U) (hsub : U ⊆ diskSet ρ) (hV : IsOpen V)
    (g : ℂ → ℂ) (hg : HolomorphicOn U g) (hgV : MapsTo g U V)
    (hroot : ∀ z ∈ U, ∀ w ∈ V, (specialize Complex.ofRealHom z Q).eval w = 0 ↔ w = g z) :
    ∃ e : ComplexChart (RootLocus Q ρ),
      e.val.source = {x | (projection x : ℂ) ∈ U ∧ x.val.2 ∈ V} ∧ e.val.target = U ∧
      EqOn e.val (fun x => (projection x : ℂ)) e.val.source ∧
      HolomorphicOn e.val.target (fun z => (e.val.symm z).val.2) := by
  classical
  let graph (z : U) : RootLocus Q ρ :=
    ⟨(⟨z, hsub z.property⟩, g z), (hroot z z.property (g z) (hgV z.property)).2 rfl⟩
  have hgraph : Continuous graph := by
    have hcg : Continuous (fun z : U => g z) :=
      continuousOn_iff_continuous_domRestrict.mp
        (fun z hz => (hg.2 z hz).continuousAt.continuousWithinAt)
    exact ((continuous_subtype_val.subtype_mk _).prodMk hcg).subtype_mk _
  obtain ⟨z₀, hz₀⟩ := hU.1
  let inv (z : ℂ) : RootLocus Q ρ := if hz : z ∈ U then graph ⟨z, hz⟩ else graph ⟨z₀, hz₀⟩
  have hinv (z : ℂ) (hz : z ∈ U) : inv z = graph ⟨z, hz⟩ := dite_eq_left hz
  let e : OpenPartialHomeomorph (RootLocus Q ρ) ℂ :=
    { toFun := fun x => (projection x : ℂ)
      invFun := inv
      source := {x | (projection x : ℂ) ∈ U ∧ x.val.2 ∈ V}
      target := U
      map_source' := fun _ hx => hx.1
      map_target' := by
        intro z hz
        change (projection (inv z) : ℂ) ∈ U ∧ (inv z).val.2 ∈ V
        rw [hinv z hz]
        exact ⟨hz, hgV hz⟩
      left_inv' := by
        intro x hx
        rw [hinv _ hx.1]
        apply Subtype.ext
        exact Prod.ext (Subtype.ext rfl) ((hroot _ hx.1 _ hx.2).1 x.property).symm
      right_inv' := by
        intro z hz
        rw [hinv z hz]
        rfl
      open_source := (hU.2.1.preimage first_continuous).inter (hV.preimage second_continuous)
      open_target := hU.2.1
      continuousOn_toFun := first_continuous.continuousOn
      continuousOn_invFun := continuousOn_iff_continuous_domRestrict.mpr (by
        convert hgraph using 1
        funext z
        exact hinv z z.property) }
  refine ⟨⟨e, hU⟩, rfl, rfl, fun _ _ => rfl, hg.1, fun z hz => ?_⟩
  apply (hg.2 z hz).congr_of_eventuallyEq
  filter_upwards [hg.1.mem_nhds hz] with w hw
  change (inv w).val.2 = g w
  rw [hinv w hw]

private lemma chart_transition {X : Type} [TopologicalSpace X] (p : X → ℂ)
    (e f : ComplexChart X) (he : EqOn e.val p e.val.source)
    (hf : EqOn f.val p f.val.source) : CompatibleCharts e f := by
  let t := e.val.symm.trans f.val
  have ht : EqOn t id t.source := by
    intro z hz
    change f.val (e.val.symm z) = z
    have hze : z ∈ e.val.target := hz.1
    have hzf : e.val.symm z ∈ f.val.source := by
      simpa only [OpenPartialHomeomorph.symm_symm, Set.mem_preimage] using hz.2
    rw [hf hzf, ← he (e.val.map_target hze), e.val.right_inv hze]
  have hts : EqOn t.symm id t.target := by
    intro z hz
    have hh := ht (t.map_target hz)
    rw [t.right_inv hz] at hh
    exact hh.symm
  change BiholomorphicPair t.source t.target t t.symm
  refine ⟨⟨t.open_source, ?_⟩, ⟨t.open_target, ?_⟩, t.mapsTo, t.symm.mapsTo,
    t.leftInvOn, t.rightInvOn⟩
  · intro z hz
    exact differentiableAt_id.congr_of_eventuallyEq
      (Filter.eventually_of_mem (t.open_source.mem_nhds hz) ht)
  · intro z hz
    exact differentiableAt_id.congr_of_eventuallyEq
      (Filter.eventually_of_mem (t.open_target.mem_nhds hz) hts)

private def chartAtlas (Q : Equation) (ρ : ℝ) : Set (ComplexChart (RootLocus Q ρ)) :=
  {e | EqOn e.val (fun x => (projection x : ℂ)) e.val.source ∧
    HolomorphicOn e.val.target (fun z => (e.val.symm z).val.2)}

private def sheetHomeomorph {Q : Equation} {ρ : ℝ} (e : ComplexChart (RootLocus Q ρ))
    {U : Set ℂ} {V : Set ℂ}
    (hs : e.val.source = {x | (projection x : ℂ) ∈ U ∧ x.val.2 ∈ V})
    (ht : e.val.target = U)
    (he : EqOn e.val (fun x => (projection x : ℂ)) e.val.source) :
    e.val.source ≃ₜ ((Subtype.val : Disk ρ → ℂ) ⁻¹' U) := by
  let sourceToDisk (x : e.val.source) : ((Subtype.val : Disk ρ → ℂ) ⁻¹' U) :=
    ⟨projection x.val, by
      have hx : (projection x.val : ℂ) ∈ U ∧ x.val.val.2 ∈ V :=
        (congrArg (fun s : Set (RootLocus Q ρ) => x.val ∈ s) hs).mp x.property
      exact hx.1⟩
  have htarget (z : ((Subtype.val : Disk ρ → ℂ) ⁻¹' U)) :
      ((z.val : Disk ρ) : ℂ) ∈ e.val.target := ht.symm ▸ z.property
  let inv (z : ((Subtype.val : Disk ρ → ℂ) ⁻¹' U)) : e.val.source :=
    ⟨e.val.symm (z.val : ℂ), e.val.map_target (htarget z)⟩
  refine
    { toFun := sourceToDisk
      invFun := inv
      left_inv := ?_
      right_inv := ?_
      continuous_toFun := (projection_continuous.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (e.val.continuousOn_symm.comp_continuous
        (continuous_subtype_val.comp continuous_subtype_val) htarget).subtype_mk _ }
  · intro x
    apply Subtype.ext
    change e.val.symm (projection x.val : ℂ) = x.val
    exact (congrArg e.val.symm (he x.property).symm).trans (e.val.left_inv x.property)
  · intro z
    apply Subtype.ext
    apply Subtype.ext
    change (projection (e.val.symm (z.val : ℂ)) : ℂ) = (z.val : ℂ)
    exact (he (e.val.map_target (htarget z))).symm.trans (e.val.right_inv (htarget z))

private theorem root_cover_atlas {Q : Equation} {ρ : ℝ} (hQ : 0 < Q.natDegree)
    (hregular : ∀ t : Disk ρ,
      (specialize Complex.ofRealHom (t : ℂ) Q).natDegree = Q.natDegree ∧
      (specialize Complex.ofRealHom (t : ℂ) Q).Separable) :
    IsCoveringMap (projection (Q := Q) (ρ := ρ)) ∧ IsAtlas (chartAtlas Q ρ) := by
  classical
  have hlocal (a : Disk ρ) :
      ∃ (U : Set ℂ) (V : Fin Q.natDegree → Set ℂ)
        (e : Fin Q.natDegree → ComplexChart (RootLocus Q ρ)),
        (a : ℂ) ∈ U ∧ IsOpen U ∧
        Pairwise (fun i j => Disjoint (V i) (V j)) ∧
        (∀ i, (e i).val.source = {x | (projection x : ℂ) ∈ U ∧ x.val.2 ∈ V i} ∧
          (e i).val.target = U ∧ e i ∈ chartAtlas Q ρ) ∧
        (∀ x : RootLocus Q ρ, (projection x : ℂ) ∈ U → ∃ i, x ∈ (e i).val.source) := by
    obtain ⟨r, g, V, hr, hsub, hg, hd, hroot, hall⟩ := root_branches hQ hregular a
    let U := Metric.ball (a : ℂ) r
    have hU : IsDomain U := ⟨(Metric.isConnected_ball hr).1, Metric.isOpen_ball, Metric.isPreconnected_ball⟩
    have hcharts (i : Fin Q.natDegree) :=
      graph_chart hU hsub (hg i).1 (g i) (hg i).2.1 (hg i).2.2
        (fun z hz => hroot z hz i)
    choose e he using hcharts
    refine ⟨U, V, e, Metric.mem_ball_self hr, hU.2.1, hd, he, ?_⟩
    intro x hx
    obtain ⟨i, hi⟩ := (hall _ hx _).1 x.property
    refine ⟨i, ?_⟩
    rw [(he i).1]
    exact ⟨hx, hi ▸ (hg i).2.2 hx⟩
  constructor
  · apply CoveringPaths.covering_bridge
    intro a
    obtain ⟨U, V, e, ha, hU, hd, he, hex⟩ := hlocal a
    let D : Set (Disk ρ) := Subtype.val ⁻¹' U
    let F (i : Fin Q.natDegree) := (e i).val.source
    have hmem (i : Fin Q.natDegree) (x : RootLocus Q ρ) :
        x ∈ F i ↔ (projection x : ℂ) ∈ U ∧ x.val.2 ∈ V i := by
      change x ∈ (e i).val.source ↔ _
      rw [(he i).1]
      rfl
    refine ⟨D, ha, hU.preimage continuous_subtype_val, range F, ?_, ?_, ?_, ?_⟩
    · rintro _ ⟨i, rfl⟩
      exact (e i).val.open_source
    · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hij
      have hij' : i ≠ j := fun eq => hij (congrArg F eq)
      refine disjoint_left.mpr fun x hx hy => ?_
      exact disjoint_left.mp (hd hij') ((hmem i x).1 hx).2 ((hmem j x).1 hy).2
    · ext x
      constructor
      · rintro ⟨_, ⟨i, rfl⟩, hx⟩
        exact ((hmem i x).1 hx).1
      · intro hx
        obtain ⟨i, hi⟩ := hex x hx
        exact ⟨F i, mem_range_self i, hi⟩
    · rintro _ ⟨i, rfl⟩
      exact ⟨sheetHomeomorph (e i) (he i).1 (he i).2.1 (he i).2.2.1, fun _ => rfl⟩
  · constructor
    · intro x
      obtain ⟨U, _, e, hx, _, _, he, hex⟩ := hlocal (projection x)
      obtain ⟨i, hi⟩ := hex x hx
      exact ⟨e i, (he i).2.2, hi⟩
    · exact fun e he f hf => chart_transition _ e f he.1 hf.1

private def fiberRoots {Q : Equation} {ρ : ℝ} (t : Disk ρ) :
    (projection (Q := Q) ⁻¹' {t}) ≃
      {w : ℂ // (specialize Complex.ofRealHom (t : ℂ) Q).eval w = 0} where
  toFun x := ⟨x.val.val.2, by
    have hx : projection x.val = t := x.property
    exact (congrArg (fun z : Disk ρ =>
      (specialize Complex.ofRealHom (z : ℂ) Q).eval x.val.val.2) hx.symm).trans x.val.property⟩
  invFun w := ⟨⟨(t, w.val), w.property⟩, rfl⟩
  left_inv x := Subtype.ext (Subtype.ext (Prod.ext x.property.symm rfl))
  right_inv _ := rfl

private theorem root_fiber_card {Q : Equation} {ρ : ℝ} (hQ : 0 < Q.natDegree)
    (t : Disk ρ) (hdegree : (specialize Complex.ofRealHom (t : ℂ) Q).natDegree = Q.natDegree)
    (hsep : (specialize Complex.ofRealHom (t : ℂ) Q).Separable) :
    Nat.card (projection (Q := Q) ⁻¹' {t}) = Q.natDegree := by
  let q := specialize Complex.ofRealHom (t : ℂ) Q
  have hq : q ≠ 0 := by
    intro h
    have hd : 0 < q.natDegree := hdegree.symm ▸ hQ
    simp [h] at hd
  rw [Nat.card_congr (fiberRoots t), ← Nat.card_congr (rootEnumeration q hq hsep), Nat.card_fin]
  exact hdegree

private theorem projection_holomorphic_in_charts {Q : Equation} {ρ : ℝ}
    (e : ComplexChart (RootLocus Q ρ)) (he : e ∈ chartAtlas Q ρ) :
    HolomorphicOn e.val.target
      ((fun x : RootLocus Q ρ => (projection x : ℂ)) ∘ e.val.symm) := by
  refine ⟨e.val.open_target, fun z hz => differentiableAt_id.congr_of_eventuallyEq ?_⟩
  filter_upwards [e.val.open_target.mem_nhds hz] with w hw
  change (projection (e.val.symm w) : ℂ) = w
  exact (he.1 (e.val.map_target hw)).symm.trans (e.val.right_inv hw)

private theorem component_cover {Q : Equation} {ρ : ℝ} (hρ : 0 < ρ)
    (hc : IsCoveringMap (projection (Q := Q) (ρ := ρ)))
    (hfin : ∀ t : Disk ρ, Finite (projection (Q := Q) ⁻¹' {t}))
    (hA : IsAtlas (chartAtlas Q ρ)) (a : RootLocus Q ρ) :
    ∃ (S : RiemannSurface (Component a)) (m : ℕ), 0 < m ∧
      let p : Component a → Disk ρ := fun x => projection x.val
      IsCovering p ∧ Function.Surjective p ∧
      (∀ t, Nat.card (p ⁻¹' {t}) = m) ∧
      ScalarHolomorphic S (fun x => (p x : ℂ)) ∧
      ScalarHolomorphic S (fun x => x.val.val.2) := by
  let := atlas_locallyPathConnected (chartAtlas Q ρ) hA
  let j := ConnectedComponents.mk a
  let p : Component a → Disk ρ := fun x => projection x.val
  let b := projection a
  let F := {x : projection (Q := Q) ⁻¹' {b} // ConnectedComponents.mk x.val = j}
  let m := Nat.card F
  have hm : 0 < m := by
    let := hfin b
    let : Nonempty F := ⟨⟨⟨a, rfl⟩, rfl⟩⟩
    exact Nat.card_pos
  have hcard (t : Disk ρ) : Nat.card (p ⁻¹' {t}) = m :=
    component_cover_card hρ hc j b t
  have hcov : IsCoveringMap p := covering_restrict_clopen hc hfin (componentSet_clopen j)
  refine ⟨componentSurface (chartAtlas Q ρ) hA j, m, hm,
    ModelCoverings.covering_of_isCoveringMap p hcov, ?_, hcard, ?_, ?_⟩
  · intro t
    have hp : 0 < Nat.card (p ⁻¹' {t}) := (hcard t).symm ▸ hm
    obtain ⟨x⟩ := (Nat.card_pos_iff.mp hp).1
    exact ⟨x.val, x.property⟩
  · exact component_scalarHolomorphic _ hA
      ⟨first_continuous, projection_holomorphic_in_charts⟩ j
  · exact component_scalarHolomorphic _ hA ⟨second_continuous, fun _ he => he.2⟩ j

theorem complexBranches : Specs.complexBranches := by
  intro ε f P hε hf hP heq
  have hdeg := positive_degree P hP hε f heq
  obtain ⟨Q, b, hb, hQ, hsq⟩ := squarefreeBranch 1 P hP hdeg
  obtain ⟨ρ, hρ, hρε, hbr⟩ := exceptional_radius b hb hε
  have hgood (t : Disk ρ) :
      let q := specialize Complex.ofRealHom (t : ℂ) Q
      q.natDegree = Q.natDegree ∧ q.Separable ∧
        ∀ w : ℂ, (specialize Complex.ofRealHom (t : ℂ) P).eval w = 0 ↔ q.eval w = 0 :=
    (hsq ℂ Complex.ofRealHom (fun _ => (t : ℂ)) (hbr t)).2
  have hregular (t : Disk ρ) :
      (specialize Complex.ofRealHom (t : ℂ) Q).natDegree = Q.natDegree ∧
      (specialize Complex.ofRealHom (t : ℂ) Q).Separable := ⟨(hgood t).1, (hgood t).2.1⟩
  obtain ⟨hcov, hA⟩ := root_cover_atlas hQ hregular
  have hcard (t : Disk ρ) := root_fiber_card hQ t (hgood t).1 (hgood t).2.1
  have hfin (t : Disk ρ) : Finite (projection (Q := Q) ⁻¹' {t}) :=
    (Nat.card_pos_iff.mp ((hcard t).symm ▸ hQ)).2
  let radius (t : Ioo (0 : ℝ) ρ) : Disk ρ :=
    ⟨(t.val : ℂ), by
      have ht := t.property
      simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht.1, Set.mem_Ioo] using ht⟩
  have hroot (t : Ioo (0 : ℝ) ρ) :
      (specialize Complex.ofRealHom (radius t : ℂ) Q).eval (f t : ℂ) = 0 := by
    apply ((hgood (radius t)).2.2 _).mp
    change (specialize Complex.ofRealHom (t.val : ℂ) P).eval (f t : ℂ) = 0
    rw [specialize_real]
    change ((specialize (RingHom.id ℝ) t.val P).map Complex.ofRealHom).eval
      (Complex.ofRealHom (f t)) = 0
    rw [Polynomial.eval_map_apply, heq t ⟨t.property.1, t.property.2.trans hρε⟩, map_zero]
  let lift (t : Ioo (0 : ℝ) ρ) : RootLocus Q ρ := ⟨(radius t, (f t : ℂ)), hroot t⟩
  have hcont : Continuous lift := by
    have hcr : Continuous radius :=
      (Complex.continuous_ofReal.comp continuous_subtype_val).subtype_mk _
    have hcf : Continuous (fun t : Ioo (0 : ℝ) ρ => f t) :=
      continuousOn_iff_continuous_domRestrict.mp (hf.mono (fun t ht => ⟨ht.1.le, ht.2.trans hρε⟩))
    exact (hcr.prodMk (Complex.continuous_ofReal.comp hcf)).subtype_mk _
  let t₀ : Ioo (0 : ℝ) ρ := ⟨ρ / 2, half_pos hρ, half_lt_self hρ⟩
  let a := lift t₀
  have hc (t : Ioo (0 : ℝ) ρ) : ConnectedComponents.mk (lift t) = ConnectedComponents.mk a := by
    let : ConnectedSpace (Ioo (0 : ℝ) ρ) :=
      isConnected_iff_connectedSpace.mp (isConnected_Ioo hρ)
    exact ConnectedComponents.coe_eq_coe'.2
      ((isPreconnected_range hcont).subset_connectedComponent (mem_range_self t₀) (mem_range_self t))
  exact ⟨ρ, Q, hρ, hρε, hQ, hgood, hcov, hcard, chartAtlas Q ρ, hA, fun _ he => he,
    lift, hcont, fun _ => ⟨rfl, rfl⟩, a, hc, component_cover hρ hcov hfin hA a⟩

end JointGeometry
