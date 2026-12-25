import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_D01_01
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Nash
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_C01_06
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_RealInstance
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Topology.Algebra.Module.Equiv.Prod

open Set
open scoped Topology

namespace JointGeometry.Nash

noncomputable section

private abbrev splitFin (n m : ℕ) :=
  EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := m)

private def AnalyticGraphChart.lift {n d k : ℕ} {M : Set (Euclidean n)}
    (c : AnalyticGraphChart M d k) (a : Euclidean d) : Euclidean n :=
  c.split.symm (a, c.height a)

private def AnalyticGraphChart.project {n d k : ℕ} {M : Set (Euclidean n)}
    (c : AnalyticGraphChart M d k) : Euclidean n →L[ℝ] Euclidean d :=
  (ContinuousLinearMap.fst ℝ _ _).comp c.split.toContinuousLinearMap

private theorem AnalyticGraphChart.lift_analytic {n d k : ℕ} {M : Set (Euclidean n)}
    (c : AnalyticGraphChart M d k) : AnalyticOnNhd ℝ c.lift c.base :=
  fun a ha => (c.split.symm.toContinuousLinearMap.analyticAt _).comp
    (analyticAt_id.prod (c.analytic_height a ha))

private theorem AnalyticGraphChart.project_lift {n d k : ℕ} {M : Set (Euclidean n)}
    (c : AnalyticGraphChart M d k) (a : Euclidean d) : c.project (c.lift a) = a := by
  simp [project, lift]

private theorem AnalyticGraphChart.lift_project {n d k : ℕ} {M : Set (Euclidean n)}
    (c : AnalyticGraphChart M d k) {x : Euclidean n} (hx : x ∈ M ∩ c.ambient) :
    c.lift (c.project x) = x := by
  rw [c.eq_graph] at hx
  obtain ⟨a, _, rfl⟩ := hx
  exact congrArg c.lift (c.project_lift a)

private theorem AnalyticGraphChart.param_project {n d k : ℕ} {M : Set (Euclidean n)}
    (c : AnalyticGraphChart M d k) (x : M) (hx : x.val ∈ c.ambient) :
    c.param ⟨c.project x.val, c.fst_mem_base hx⟩ = x :=
  Subtype.ext (c.lift_project ⟨x.property, hx⟩)

/-- The local ambient description lets analytic maps be composed before taking charts. -/
private def LocallyAnalyticExtension {n m : ℕ} {M : Set (Euclidean n)}
    {N : Set (Euclidean m)} (f : M → N) : Prop :=
  ∀ x : M, ∃ (U : Set (Euclidean n)) (F : Euclidean n → Euclidean m),
    IsOpen U ∧ x.val ∈ U ∧ AnalyticOnNhd ℝ F U ∧
    ∀ y : M, y.val ∈ U → F y.val = (f y).val

private theorem IsAnalyticMap.localExtension {n m : ℕ} {M : Set (Euclidean n)}
    {N : Set (Euclidean m)} {f : M → N} (hf : IsAnalyticMap f) :
    LocallyAnalyticExtension f := by
  intro x
  obtain ⟨d, k, e, l, c, b, W, h, hx, _, hWo, hxW, hh, hW, heq⟩ := hf x
  refine ⟨c.ambient ∩ c.project ⁻¹' W, b.lift ∘ h ∘ c.project,
    c.isOpen_ambient.inter (hWo.preimage c.project.continuous), ⟨hx, hxW⟩, ?_, ?_⟩
  · intro y hy
    apply AnalyticAt.comp (f := h ∘ c.project) (g := b.lift)
    · exact b.lift_analytic _ (heq ⟨c.project y, hy.2⟩).choose
    · exact (hh _ hy.2).comp (c.project.analyticAt y)
  · intro y hy
    obtain ⟨ha, hval⟩ := heq ⟨c.project y.val, hy.2⟩
    change _ = b.param ⟨h (c.project y.val), ha⟩ at hval
    have hcy : c.param ⟨c.project y.val, hW hy.2⟩ = y :=
      c.param_project y hy.1
    rw [hcy] at hval
    exact (congrArg Subtype.val hval).symm

private theorem analyticMap_of_localExtension {n m : ℕ} {M : Set (Euclidean n)}
    {N : Set (Euclidean m)} {f : M → N}
    (hM : IsEmbeddedAnalyticManifold M) (hN : IsEmbeddedAnalyticManifold N)
    (hf : LocallyAnalyticExtension f) : IsAnalyticMap f := by
  intro x
  obtain ⟨d, k, c, hc⟩ := hM x
  obtain ⟨e, l, b, hb⟩ := hN (f x)
  obtain ⟨U, F, hU, hx, hF, hEq⟩ := hf x
  let W := c.base ∩ c.lift ⁻¹' (U ∩ F ⁻¹' b.ambient)
  have ho : IsOpen (U ∩ F ⁻¹' b.ambient) :=
    hF.continuousOn.isOpen_inter_preimage hU b.isOpen_ambient
  have hWo : IsOpen W := c.lift_analytic.continuousOn.isOpen_inter_preimage c.isOpen_base ho
  have hxW : c.project x.val ∈ W := by
    refine ⟨c.fst_mem_base hc, ?_⟩
    change c.lift (c.project x.val) ∈ U ∩ F ⁻¹' b.ambient
    rw [c.lift_project ⟨x.property, hc⟩]
    exact ⟨hx, by change F x.val ∈ b.ambient; rwa [hEq x hx]⟩
  refine ⟨d, k, e, l, c, b, W, b.project ∘ F ∘ c.lift, hc, hb, hWo, hxW, ?_,
    fun _ ha => ha.1, ?_⟩
  · intro a ha
    exact (b.project.analyticAt _).comp ((hF _ ha.2.1).comp (c.lift_analytic _ ha.1))
  · intro a
    let y := c.param ⟨a.val, a.property.1⟩
    have hy : (f y).val = F (c.lift a.val) := (hEq y a.property.2.1).symm
    have hby : (f y).val ∈ b.ambient := hy ▸ a.property.2.2
    refine ⟨?_, ?_⟩
    · change b.project (F (c.lift a.val)) ∈ b.base
      rw [← hy]
      exact b.fst_mem_base hby
    · apply Subtype.ext
      change (f y).val = b.lift (b.project (F (c.lift a.val)))
      rw [← hy, b.lift_project ⟨(f y).property, hby⟩]

private theorem LocallyAnalyticExtension.comp {n m p : ℕ} {M : Set (Euclidean n)}
    {N : Set (Euclidean m)} {P : Set (Euclidean p)} {f : M → N} {g : N → P}
    (hg : LocallyAnalyticExtension g) (hf : LocallyAnalyticExtension f) :
    LocallyAnalyticExtension (g ∘ f) := by
  intro x
  obtain ⟨U, F, hU, hx, hF, hEf⟩ := hf x
  obtain ⟨V, G, hV, hy, hG, hEg⟩ := hg (f x)
  refine ⟨U ∩ F ⁻¹' V, G ∘ F, hF.continuousOn.isOpen_inter_preimage hU hV,
    ⟨hx, by change F x.val ∈ V; rwa [hEf x hx]⟩, ?_, ?_⟩
  · exact hG.comp (hF.mono inter_subset_left) (fun _ hz => hz.2)
  · intro y hy
    have h := hEf y hy.1
    exact (congrArg G h).trans (hEg (f y) (h ▸ hy.2))

open GEO13_C01_06
open OrderedRing (Term Formula)

private theorem semialgebraic_inter {n : ℕ} {A B : Set (Euclidean n)}
    (hA : IsSemialgebraic A) (hB : IsSemialgebraic B) : IsSemialgebraic (A ∩ B) := by
  obtain ⟨a, ha, hfa⟩ := hA
  obtain ⟨b, hb, hfb⟩ := hB
  refine ⟨.conj a b, by change (a.isQF && b.isQF) = true; simp [show a.isQF = true from ha, show b.isQF = true from hb], fun x => ?_⟩
  rw [image_inter (coordinates n).injective]
  exact and_congr (hfa x) (hfb x)

private theorem semialgebraic_univ (n : ℕ) : IsSemialgebraic (univ : Set (Euclidean n)) :=
  ⟨.verum, rfl, by simp [image_univ_of_surjective (coordinates n).surjective, Formula.realize,
    Formula.interpret]⟩

private theorem eval_term {n : ℕ} (x : Fin n → ℝ) (t : Term ℝ n) :
    MvPolynomial.eval x t.toPolynomial = t.eval (RingHom.id ℝ) x := by
  rw [← MvPolynomial.eval₂_id]
  exact Term.eval_toPolynomial (RingHom.id ℝ) x t

private theorem semialgebraic_sign {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (s : OrderedRing.Sign) :
    IsSemialgebraic {x : Euclidean n | s.holds (MvPolynomial.eval (coordinates n x) p)} := by
  obtain ⟨t, rfl⟩ := Term.toPolynomial_surjective p
  refine ⟨.atom s t, rfl, fun x => ?_⟩
  change (∃ y, s.holds (MvPolynomial.eval (coordinates n y) t.toPolynomial) ∧
    coordinates n y = x) ↔ s.holds (t.eval (RingHom.id ℝ) x)
  simp only [eval_term]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact hy
  · intro hx
    exact ⟨(coordinates n).symm x, by simpa, (coordinates n).apply_symm_apply x⟩

private theorem semialgebraic_polynomial_preimage_euclidean {n m : ℕ}
    {S : Set (Euclidean m)} (hS : IsSemialgebraic S) (p : Fin m → MvPolynomial (Fin n) ℝ) :
    IsSemialgebraic (polynomialMap p ⁻¹' S) := by
  unfold IsSemialgebraic
  have h := semialgebraic_polynomial_preimage (RingHom.id ℝ) hS p
  rw [← show coordinates n '' (polynomialMap p ⁻¹' S) =
    (fun x i => MvPolynomial.eval₂ (RingHom.id ℝ) x (p i)) ⁻¹' (coordinates m '' S) from ?_] at h
  · exact h
  · ext x
    simp only [Set.mem_preimage, Set.mem_image, MvPolynomial.eval₂_id]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨_, hy, (coordinates m).apply_symm_apply _⟩
    · rintro ⟨y, hy, he⟩
      refine ⟨(coordinates n).symm x, ?_, (coordinates n).apply_symm_apply _⟩
      simpa [polynomialMap, ← he] using hy

private theorem linearMap_polynomial {n m : ℕ} (L : Euclidean n →L[ℝ] Euclidean m) :
    ∃ p, polynomialMap p = L := by
  classical
  let T := (coordinates m).toLinearEquiv.toLinearMap ∘ₗ
    L.toLinearMap ∘ₗ (coordinates n).symm.toLinearEquiv.toLinearMap
  refine ⟨fun j => ∑ i : Fin n, MvPolynomial.C (T (Pi.single i 1) j) * MvPolynomial.X i,
    funext fun x => (coordinates m).injective ?_⟩
  rw [polynomialMap, ContinuousLinearEquiv.apply_symm_apply]
  ext j
  change MvPolynomial.eval (coordinates n x) _ = T (coordinates n x) j
  have h (v : Fin n → ℝ) : (∑ i : Fin n, v i • Pi.single i 1) = v := by
    have hs (i : Fin n) : v i • Pi.single i (1 : ℝ) = Pi.single i (v i) := by
      ext j
      by_cases h : j = i <;> simp [h]
    simp [hs, Finset.univ_sum_single]
  conv_rhs => rw [← h (coordinates n x), map_sum]
  simp [Finset.sum_apply, mul_comm]

private theorem semialgebraic_linear_preimage {n m : ℕ}
    {S : Set (Euclidean m)} (hS : IsSemialgebraic S) (L : Euclidean n →L[ℝ] Euclidean m) :
    IsSemialgebraic (L ⁻¹' S) := by
  obtain ⟨p, hp⟩ := linearMap_polynomial L
  simpa [hp] using semialgebraic_polynomial_preimage_euclidean hS p

private theorem polynomialMap_analytic {n m : ℕ} (p : Fin m → MvPolynomial (Fin n) ℝ) :
    AnalyticOnNhd ℝ (polynomialMap p) univ := by
  have h (t : Term ℝ n) (x : Euclidean n) :
      AnalyticAt ℝ (fun y => t.eval (RingHom.id ℝ) (coordinates n y)) x := by
    induction t with
    | const a => exact analyticAt_const
    | var i => exact (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n => ℝ) i).analyticAt x
    | add a b ha hb => exact ha.add hb
    | mul a b ha hb => exact ha.mul hb
    | neg a ha => exact ha.neg
  intro x _
  change AnalyticAt ℝ ((coordinates m).symm ∘
    (fun y i => MvPolynomial.eval (coordinates n y) (p i))) x
  apply AnalyticAt.comp ((coordinates m).symm.toContinuousLinearMap.analyticAt _)
  apply analyticAt_pi_iff.mpr
  intro j
  obtain ⟨t, ht⟩ := Term.toPolynomial_surjective (p j)
  simpa only [← ht, eval_term] using h t x

private theorem semialgebraic_ball {n : ℕ} (a : Euclidean n) {r : ℝ} (hr : 0 < r) :
    IsSemialgebraic (Metric.ball a r) := by
  let p : MvPolynomial (Fin n) ℝ :=
    MvPolynomial.C (r ^ 2) - ∑ i, (MvPolynomial.X i - MvPolynomial.C (coordinates n a i)) ^ 2
  convert semialgebraic_sign p .positive using 1
  ext x
  change dist x a < r ↔ 0 < MvPolynomial.eval (coordinates n x) p
  rw [← sq_lt_sq₀ dist_nonneg hr.le]
  simp only [p, map_sub, map_sum, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X, sub_pos,
    EuclideanSpace.dist_sq_eq, Real.dist_eq, sq_abs]
  rfl

private theorem coordinates_split_left {n m : ℕ} (x : Euclidean (n + m)) (i : Fin n) :
    coordinates n ((splitFin n m x).1) i = coordinates (n + m) x (Fin.castAdd m i) := rfl

private theorem coordinates_split_right {n m : ℕ} (x : Euclidean (n + m)) (i : Fin m) :
    coordinates m ((splitFin n m x).2) i = coordinates (n + m) x (Fin.natAdd n i) := rfl

private theorem coordinates_unsplit {n m : ℕ} (x : Euclidean n) (y : Euclidean m) :
    coordinates (n + m) ((splitFin n m).symm (x, y)) =
      Fin.append (coordinates n x) (coordinates m y) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · rw [Fin.append_left, ← coordinates_split_left, ContinuousLinearEquiv.apply_symm_apply]
  · rw [Fin.append_right, ← coordinates_split_right, ContinuousLinearEquiv.apply_symm_apply]

/-- The graph in the Euclidean space of concatenated input and output coordinates. -/
private def graphSet {n m : ℕ} {M : Set (Euclidean n)} {N : Set (Euclidean m)}
    (f : M → N) : Set (Euclidean (n + m)) :=
  {z | ∃ x : M, x.val = (splitFin n m z).1 ∧ (f x).val = (splitFin n m z).2}

private def tupleMap {n m : ℕ} {M : Set (Euclidean n)} {N : Set (Euclidean m)}
    (f : M → N) : (coordinates n '' M : Set (Fin n → ℝ)) → Fin m → ℝ := fun x =>
    coordinates m (f ⟨(coordinates n).symm x.val, by
      obtain ⟨y, hy, he⟩ := x.property
      rwa [← he, ContinuousLinearEquiv.symm_apply_apply]⟩).val

private theorem graphSet_iff {n m : ℕ} {M : Set (Euclidean n)} {N : Set (Euclidean m)}
    (f : M → N) : IsSemialgebraic (graphSet f) ↔ HasSemialgebraicGraph f := by
  change OrderedRing.IsSemialgebraic (coordinates (n + m) '' graphSet f) ↔
    OrderedRing.IsSemialgebraic (OrderedRing.graphOn (tupleMap f))
  suffices h : coordinates (n + m) '' graphSet f = OrderedRing.graphOn (tupleMap f) by rw [h]
  ext z
  constructor
  · rintro ⟨y, ⟨x, hx, hfx⟩, rfl⟩
    refine ⟨⟨coordinates n x.val, mem_image_of_mem _ x.property⟩, ?_⟩
    simp only [tupleMap, ContinuousLinearEquiv.symm_apply_apply, Subtype.coe_eta]
    rw [hx, hfx, ← coordinates_unsplit, ContinuousLinearEquiv.symm_apply_apply]
  · rintro ⟨x, rfl⟩
    have hx : (coordinates n).symm x.val ∈ M := by
      obtain ⟨y, hy, he⟩ := x.property
      rwa [← he, ContinuousLinearEquiv.symm_apply_apply]
    let y : M := ⟨(coordinates n).symm x.val, hx⟩
    refine ⟨(splitFin n m).symm (y.val, (f y).val), ?_, ?_⟩
    · change ∃ x : M, x.val = _ ∧ (f x).val = _
      rw [ContinuousLinearEquiv.apply_symm_apply]
      exact ⟨y, rfl, rfl⟩
    · rw [coordinates_unsplit]
      simp [y, tupleMap]

private theorem polynomial_graph {n m : ℕ} {M : Set (Euclidean n)} {N : Set (Euclidean m)}
    (p : Fin m → MvPolynomial (Fin n) ℝ) (hp : MapsTo (polynomialMap p) M N)
    (hM : IsSemialgebraic M) :
    HasSemialgebraicGraph (fun x : M => (⟨polynomialMap p x.val, hp x.property⟩ : N)) := by
  apply (graphSet_iff _).mp
  let left := (ContinuousLinearMap.fst ℝ (Euclidean n) (Euclidean m)).comp
    (splitFin n m).toContinuousLinearMap
  let q (i : Fin m) : MvPolynomial (Fin (n + m)) ℝ :=
    MvPolynomial.X (Fin.natAdd n i) - MvPolynomial.rename (Fin.castAdd m) (p i)
  let Z (i : Fin m) := {z : Euclidean (n + m) |
    OrderedRing.Sign.zero.holds (MvPolynomial.eval (coordinates (n + m) z) (q i))}
  have hz : IsSemialgebraic (⋂ i, Z i) := by
    unfold IsSemialgebraic
    rw [Set.image_iInter (coordinates (n + m)).bijective]
    exact (semialgebraic_finiteBoolean (RingHom.id ℝ) _ fun i =>
      semialgebraic_sign (q i) .zero).1
  convert semialgebraic_inter (semialgebraic_linear_preimage hM left) hz using 1
  ext z
  have he (i : Fin m) : z ∈ Z i ↔
      coordinates m ((splitFin n m z).2) i =
        coordinates m (polynomialMap p ((splitFin n m z).1)) i := by
    simp only [Z, mem_ofPred_eq, OrderedRing.Sign.holds, q, map_sub, MvPolynomial.eval_X,
      MvPolynomial.eval_rename, ← coordinates_split_right, sub_eq_zero, polynomialMap,
      ContinuousLinearEquiv.apply_symm_apply]
    rfl
  simp only [graphSet, mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_iInter, he,
    ← funext_iff, (coordinates m).injective.eq_iff]
  constructor
  · rintro ⟨x, hx, hfx⟩
    change (splitFin n m z).1 ∈ M ∧
      (splitFin n m z).2 = polynomialMap p (splitFin n m z).1
    exact ⟨hx ▸ x.property, hx ▸ hfx.symm⟩
  · rintro ⟨hx, hzx⟩
    exact ⟨⟨_, hx⟩, rfl, hzx.symm⟩

private theorem semialgebraic_range {n m : ℕ} {M : Set (Euclidean n)} {N : Set (Euclidean m)}
    {f : M → N} (hf : HasSemialgebraicGraph f) :
    IsSemialgebraic (range fun x => (f x).val) := by
  have hg : OrderedRing.IsSemialgebraic (OrderedRing.graphOn (tupleMap f)) := hf
  have h := semialgebraic_projection (RingHom.id ℝ) hg (Fin.natAddEmb n)
  unfold IsSemialgebraic
  suffices he : coordinates m '' (range fun x => (f x).val) =
      (fun x => x ∘ Fin.natAddEmb n) '' OrderedRing.graphOn (tupleMap f) by
    rw [he]
    exact h
  · ext y
    constructor
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      exact ⟨_, ⟨⟨coordinates n x.val, mem_image_of_mem _ x.property⟩, rfl⟩, by
        funext i
        simp [tupleMap]⟩
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      obtain ⟨a, ha, he⟩ := x.property
      refine ⟨(f ⟨a, ha⟩).val, ⟨⟨a, ha⟩, rfl⟩, ?_⟩
      funext i
      simp only [Function.comp_apply, Fin.natAddEmb_apply, Fin.append_right, tupleMap]
      have hx : (coordinates n).symm x.val = a := by rw [← he]; simp
      exact congrArg (fun b : M => coordinates m (f b).val i) (Subtype.ext hx.symm)

private theorem semialgebraic_graph_comp {n m p : ℕ} {M : Set (Euclidean n)}
    {N : Set (Euclidean m)} {P : Set (Euclidean p)} {f : M → N} {g : N → P}
    (hf : HasSemialgebraicGraph f) (hg : HasSemialgebraicGraph g) :
    HasSemialgebraicGraph (g ∘ f) := by
  have hN (x : coordinates n '' M) : tupleMap f x ∈ coordinates m '' N :=
    mem_image_of_mem _ (f _).property
  have h := mapComposition (tupleMap f) (tupleMap g) hN hf hg
  change OrderedRing.IsSemialgebraicMap (tupleMap (g ∘ f))
  convert h using 1
  funext x
  simp [tupleMap, Function.comp_apply]

private theorem semialgebraic_graph_inverse {n m : ℕ} {M : Set (Euclidean n)}
    {N : Set (Euclidean m)} {e : M ≃ N} (he : HasSemialgebraicGraph e) :
    HasSemialgebraicGraph e.symm := by
  let swap := ((splitFin m n).trans
    ((ContinuousLinearEquiv.prodComm ℝ (Euclidean m) (Euclidean n)).trans
      (splitFin n m).symm)).toContinuousLinearMap
  apply (graphSet_iff _).mp
  have h := semialgebraic_linear_preimage ((graphSet_iff e).mpr he) swap
  convert h using 1
  ext z
  have hs : splitFin n m (swap z) = ((splitFin m n z).2, (splitFin m n z).1) := by
    change splitFin n m ((splitFin n m).symm _) = _
    rw [ContinuousLinearEquiv.apply_symm_apply]
    rfl
  simp only [graphSet, mem_ofPred_eq, mem_preimage, hs]
  constructor
  · rintro ⟨y, hy, hey⟩
    exact ⟨e.symm y, hey, by simpa using hy⟩
  · rintro ⟨x, hx, hex⟩
    exact ⟨e x, hex, by simpa using hx⟩

theorem nashPolynomialRestrictions : Specs.GEO13_D01_01.PolynomialRestrictions := by
  intro n m M N p hp hM hN
  refine ⟨hM, hN, analyticMap_of_localExtension hM.1 hN.1 ?_, polynomial_graph p hp hM.2⟩
  intro x
  exact ⟨univ, polynomialMap p, isOpen_univ, trivial, polynomialMap_analytic p, fun _ _ => rfl⟩

theorem nashCompositions : Specs.GEO13_D01_01.Compositions := by
  intro n m p M N P f g hf hg
  exact ⟨hf.1, hg.2.1, analyticMap_of_localExtension hf.1.1 hg.2.1.1
    (hg.2.2.1.localExtension.comp hf.2.2.1.localExtension),
    semialgebraic_graph_comp hf.2.2.2 hg.2.2.2⟩

theorem nashInverses : Specs.GEO13_D01_01.Inverses := by
  intro n m M N e he ha
  exact ⟨he.2.1, he.1, ha, semialgebraic_graph_inverse he.2.2.2⟩

private def AnalyticGraphChart.restrictOpen {n d k : ℕ} {M U : Set (Euclidean n)}
    (c : AnalyticGraphChart M d k) (hU : IsOpen U) :
    AnalyticGraphChart (M ∩ U) d k where
  split := c.split
  ambient := c.ambient
  isOpen_ambient := c.isOpen_ambient
  base := c.base ∩ c.lift ⁻¹' U
  isOpen_base := c.lift_analytic.continuousOn.isOpen_inter_preimage c.isOpen_base hU
  height := c.height
  analytic_height := c.analytic_height.mono inter_subset_left
  eq_graph := by
    ext x
    change x ∈ (M ∩ U) ∩ c.ambient ↔ x ∈ c.lift '' (c.base ∩ c.lift ⁻¹' U)
    have he : c.lift '' c.base = M ∩ c.ambient := c.eq_graph.symm
    constructor
    · rintro ⟨⟨hx, hu⟩, hc⟩
      obtain ⟨a, ha, rfl⟩ := he.symm ▸ (show x ∈ M ∩ c.ambient from ⟨hx, hc⟩)
      exact ⟨a, ⟨ha, hu⟩, rfl⟩
    · rintro ⟨a, ⟨ha, hu⟩, rfl⟩
      have hx : c.lift a ∈ M ∩ c.ambient := he ▸ mem_image_of_mem c.lift ha
      exact ⟨⟨hx.1, hu⟩, hx.2⟩

private theorem embedded_inter_open {n : ℕ} {M U : Set (Euclidean n)}
    (hM : IsEmbeddedAnalyticManifold M) (hU : IsOpen U) :
    IsEmbeddedAnalyticManifold (M ∩ U) := by
  intro x
  obtain ⟨d, k, c, hc⟩ := hM ⟨x.val, x.property.1⟩
  exact ⟨d, k, c.restrictOpen hU, hc⟩

private theorem embedded_open {n : ℕ} {V : Set (Euclidean n)} (hV : IsOpen V) :
    IsEmbeddedAnalyticManifold V := by
  let : Unique (Euclidean 0) := ⟨⟨0⟩, fun x => (coordinates 0).injective (funext fun i => Fin.elim0 i)⟩
  let c : AnalyticGraphChart V n 0 :=
    { split := (ContinuousLinearEquiv.prodUnique ℝ (Euclidean n) (Euclidean 0)).symm
      ambient := univ
      isOpen_ambient := isOpen_univ
      base := V
      isOpen_base := hV
      height := fun _ => 0
      analytic_height := fun _ _ => analyticAt_const
      eq_graph := by simp }
  exact fun _ => ⟨n, 0, c, trivial⟩

theorem nashCharts : Specs.GEO13_D01_01.Charts := by
  intro n d M hM x
  obtain ⟨k, c, hc⟩ := hM.1 x
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp c.isOpen_ambient x.val hc
  -- The graph chart supplies the projection and its analytic inverse. The ball
  -- gives this restriction a semialgebraic ambient neighborhood.
  let U := Metric.ball x.val r
  have hU : IsOpen U := Metric.isOpen_ball
  have hUs : IsSemialgebraic U := semialgebraic_ball _ hr
  let V := c.base ∩ c.lift ⁻¹' U
  have hV : IsOpen V := c.lift_analytic.continuousOn.isOpen_inter_preimage c.isOpen_base hU
  let e : (M ∩ U : Set (Euclidean n)) ≃ V :=
    { toFun := fun y => ⟨c.project y.val,
        c.fst_mem_base (x := ⟨y.val, y.property.1⟩) (hsub y.property.2), by
          change c.lift (c.project y.val) ∈ U
          rw [c.lift_project ⟨y.property.1, hsub y.property.2⟩]
          exact y.property.2⟩
      invFun := fun a => ⟨c.lift a.val, (c.param ⟨a.val, a.property.1⟩).property, a.property.2⟩
      left_inv := fun y => Subtype.ext (c.lift_project ⟨y.property.1, hsub y.property.2⟩)
      right_inv := fun a => Subtype.ext (c.project_lift a.val) }
  have hMV : IsSemialgebraic (M ∩ U) := semialgebraic_inter hM.2 hUs
  have hMe : IsEmbeddedAnalyticManifold M := fun y => by
    obtain ⟨l, b, hy⟩ := hM.1 y
    exact ⟨d, l, b, hy⟩
  have hDU := embedded_inter_open hMe hU
  have hVe := embedded_open hV
  have hGraph : HasSemialgebraicGraph e := by
    obtain ⟨p, hp⟩ := linearMap_polynomial c.project
    have hP : MapsTo (polynomialMap p) (M ∩ U) V := by
      intro y hy
      rw [hp]
      exact (e ⟨y, hy⟩).property
    have heq : (fun y : (M ∩ U : Set (Euclidean n)) =>
        (⟨polynomialMap p y.val, hP y.property⟩ : V)) = (e : _ → _) := by
      funext y
      exact Subtype.ext (congrFun hp y.val)
    exact heq ▸ polynomial_graph p hP hMV
  have hVs : IsSemialgebraic V := by
    have heq : (range fun a => (e a).val) = V := by
      ext y
      exact ⟨fun ⟨a, ha⟩ => ha ▸ (e a).property,
        fun hy => ⟨e.symm ⟨y, hy⟩, congrArg Subtype.val (e.apply_symm_apply ⟨y, hy⟩)⟩⟩
    exact heq ▸ semialgebraic_range hGraph
  have hF : IsAnalyticMap e := analyticMap_of_localExtension hDU hVe fun y =>
    ⟨univ, c.project, isOpen_univ, trivial, fun z _ => c.project.analyticAt z, fun _ _ => rfl⟩
  have hG : IsAnalyticMap e.symm := analyticMap_of_localExtension hVe hDU fun y =>
    ⟨c.base, c.lift, c.isOpen_base, y.property.1, c.lift_analytic, fun _ _ => rfl⟩
  have hNash : IsNashMap e := ⟨⟨hDU, hMV⟩, ⟨hVe, hVs⟩, hF, hGraph⟩
  exact ⟨U, V, hU, Metric.mem_ball_self hr, hUs, hV, hVs, e, hNash, nashInverses e hNash hG⟩

private def firstBlock (n m : ℕ) : Euclidean (n + m) →L[ℝ] Euclidean n :=
  (ContinuousLinearMap.fst ℝ _ _).comp (splitFin n m).toContinuousLinearMap

private def secondBlock (n m : ℕ) : Euclidean (n + m) →L[ℝ] Euclidean m :=
  (ContinuousLinearMap.snd ℝ _ _).comp (splitFin n m).toContinuousLinearMap

private theorem semialgebraic_cartesian {n m : ℕ} {M : Set (Euclidean n)}
    {N : Set (Euclidean m)} (hM : IsSemialgebraic M) (hN : IsSemialgebraic N) :
    IsSemialgebraic (cartesian M N) :=
  semialgebraic_inter (semialgebraic_linear_preimage hM (firstBlock n m))
    (semialgebraic_linear_preimage hN (secondBlock n m))

private theorem cartesian_open {n m : ℕ} {M : Set (Euclidean n)}
    {N : Set (Euclidean m)} (hM : IsOpen M) (hN : IsOpen N) :
    IsOpen (cartesian M N) :=
  (hM.prod hN).preimage (splitFin n m).continuous

private def AnalyticGraphChart.cartesianChart {n m d k e l : ℕ}
    {M : Set (Euclidean n)} {N : Set (Euclidean m)}
    (c : AnalyticGraphChart M d k) (b : AnalyticGraphChart N e l) :
    AnalyticGraphChart (cartesian M N) (d + e) (k + l) where
  split := (splitFin n m).trans ((c.split.prodCongr b.split).trans
    ((ContinuousLinearEquiv.prodProdProdComm ℝ _ _ _ _).trans
      ((splitFin d e).symm.prodCongr (splitFin k l).symm)))
  ambient := cartesian c.ambient b.ambient
  isOpen_ambient := cartesian_open c.isOpen_ambient b.isOpen_ambient
  base := cartesian c.base b.base
  isOpen_base := cartesian_open c.isOpen_base b.isOpen_base
  height := fun z => (splitFin k l).symm
    (c.height (firstBlock d e z), b.height (secondBlock d e z))
  analytic_height := by
    intro x hx
    have h₁ := (c.analytic_height (firstBlock d e x) hx.1).comp
      ((firstBlock d e).analyticAt x)
    have h₂ := (b.analytic_height (secondBlock d e x) hx.2).comp
      ((secondBlock d e).analyticAt x)
    exact AnalyticAt.comp ((splitFin k l).symm.toContinuousLinearMap.analyticAt _) (h₁.prod h₂)
  eq_graph := by
    have hsplit (z : Euclidean (d + e)) (w : Euclidean (k + l)) :
        ((splitFin n m).trans ((c.split.prodCongr b.split).trans
          ((ContinuousLinearEquiv.prodProdProdComm ℝ _ _ _ _).trans
            ((splitFin d e).symm.prodCongr (splitFin k l).symm)))).symm (z, w) =
        (splitFin n m).symm
          (c.split.symm ((splitFin d e z).1, (splitFin k l w).1),
           b.split.symm ((splitFin d e z).2, (splitFin k l w).2)) := rfl
    simp only [hsplit, ContinuousLinearEquiv.apply_symm_apply]
    change cartesian M N ∩ cartesian c.ambient b.ambient =
      (fun z => (splitFin n m).symm
        (c.lift (firstBlock d e z), b.lift (secondBlock d e z))) '' cartesian c.base b.base
    ext z
    constructor
    · rintro ⟨⟨hM, hN⟩, ⟨hc, hb⟩⟩
      have ha : (splitFin n m z).1 ∈ M ∩ c.ambient := ⟨hM, hc⟩
      have hd : (splitFin n m z).2 ∈ N ∩ b.ambient := ⟨hN, hb⟩
      rw [c.eq_graph] at ha
      rw [b.eq_graph] at hd
      obtain ⟨a, ha, hza⟩ := ha
      obtain ⟨u, hu, hzu⟩ := hd
      refine ⟨(splitFin d e).symm (a, u), ?_, ?_⟩
      · change splitFin d e ((splitFin d e).symm (a, u)) ∈ c.base ×ˢ b.base
        rw [ContinuousLinearEquiv.apply_symm_apply]
        exact ⟨ha, hu⟩
      · change (splitFin n m).symm
          (c.lift ((splitFin d e ((splitFin d e).symm (a, u))).1),
           b.lift ((splitFin d e ((splitFin d e).symm (a, u))).2)) = z
        rw [ContinuousLinearEquiv.apply_symm_apply]
        change (splitFin n m).symm (c.lift a, b.lift u) = z
        rw [show c.lift a = (splitFin n m z).1 from hza,
          show b.lift u = (splitFin n m z).2 from hzu, Prod.eta,
          ContinuousLinearEquiv.symm_apply_apply]
    · rintro ⟨a, ha, rfl⟩
      let hc := c.param ⟨firstBlock d e a, ha.1⟩
      let hb := b.param ⟨secondBlock d e a, ha.2⟩
      change (splitFin n m ((splitFin n m).symm _ ) ∈ M ×ˢ N) ∧
        (splitFin n m ((splitFin n m).symm _) ∈ c.ambient ×ˢ b.ambient)
      simp only [ContinuousLinearEquiv.apply_symm_apply]
      exact ⟨⟨hc.property, hb.property⟩,
        ⟨c.param_mem_ambient ⟨_, ha.1⟩, b.param_mem_ambient ⟨_, ha.2⟩⟩⟩

private theorem embedded_cartesian {n m : ℕ} {M : Set (Euclidean n)}
    {N : Set (Euclidean m)} (hM : IsEmbeddedAnalyticManifold M)
    (hN : IsEmbeddedAnalyticManifold N) : IsEmbeddedAnalyticManifold (cartesian M N) := by
  intro x
  obtain ⟨d, k, c, hc⟩ := hM ⟨firstBlock n m x.val, x.property.1⟩
  obtain ⟨e, l, b, hb⟩ := hN ⟨secondBlock n m x.val, x.property.2⟩
  exact ⟨d + e, k + l, c.cartesianChart b, ⟨hc, hb⟩⟩

private theorem affineNash_cartesian {n m : ℕ} {M : Set (Euclidean n)}
    {N : Set (Euclidean m)} (hM : IsAffineNashManifold M) (hN : IsAffineNashManifold N) :
    IsAffineNashManifold (cartesian M N) :=
  ⟨embedded_cartesian hM.1 hN.1, semialgebraic_cartesian hM.2 hN.2⟩

private theorem LocallyAnalyticExtension.cartesian {n m p q : ℕ}
    {M : Set (Euclidean n)} {N : Set (Euclidean m)} {P : Set (Euclidean p)}
    {Q : Set (Euclidean q)} {f : M → P} {g : N → Q}
    (hf : LocallyAnalyticExtension f) (hg : LocallyAnalyticExtension g) :
    LocallyAnalyticExtension (cartesianMap f g) := by
  intro x
  obtain ⟨U, F, hU, hx, hF, hEqF⟩ := hf ⟨firstBlock n m x.val, x.property.1⟩
  obtain ⟨V, G, hV, hy, hG, hEqG⟩ := hg ⟨secondBlock n m x.val, x.property.2⟩
  let H := fun z => (splitFin p q).symm (F (firstBlock n m z), G (secondBlock n m z))
  refine ⟨Nash.cartesian U V, H, cartesian_open hU hV, ⟨hx, hy⟩, ?_, ?_⟩
  · intro y hy
    have h₁ := (hF (firstBlock n m y) hy.1).comp ((firstBlock n m).analyticAt y)
    have h₂ := (hG (secondBlock n m y) hy.2).comp ((secondBlock n m).analyticAt y)
    exact AnalyticAt.comp ((splitFin p q).symm.toContinuousLinearMap.analyticAt _) (h₁.prod h₂)
  · intro y hy
    change _ = (splitFin p q).symm
      ((f ⟨firstBlock n m y.val, y.property.1⟩).val,
       (g ⟨secondBlock n m y.val, y.property.2⟩).val)
    exact congrArg (splitFin p q).symm (Prod.ext (hEqF ⟨_, y.property.1⟩ hy.1)
      (hEqG ⟨_, y.property.2⟩ hy.2))

private theorem semialgebraic_graph_cartesian {n m p q : ℕ} {M : Set (Euclidean n)}
    {N : Set (Euclidean m)} {P : Set (Euclidean p)} {Q : Set (Euclidean q)}
    {f : M → P} {g : N → Q}
    (hf : HasSemialgebraicGraph f) (hg : HasSemialgebraicGraph g) :
    HasSemialgebraicGraph (cartesianMap f g) := by
  let X := firstBlock (n + m) (p + q)
  let Y := secondBlock (n + m) (p + q)
  let L := (splitFin n p).symm.toContinuousLinearMap.comp
    (((firstBlock n m).comp X).prod ((firstBlock p q).comp Y))
  let R := (splitFin m q).symm.toContinuousLinearMap.comp
    (((secondBlock n m).comp X).prod ((secondBlock p q).comp Y))
  apply (graphSet_iff _).mp
  have h := semialgebraic_inter (semialgebraic_linear_preimage ((graphSet_iff f).mpr hf) L)
    (semialgebraic_linear_preimage ((graphSet_iff g).mpr hg) R)
  convert h using 1
  ext z
  have hL : splitFin n p (L z) = (firstBlock n m (X z), firstBlock p q (Y z)) :=
    (splitFin n p).apply_symm_apply _
  have hR : splitFin m q (R z) = (secondBlock n m (X z), secondBlock p q (Y z)) :=
    (splitFin m q).apply_symm_apply _
  simp only [graphSet, mem_ofPred_eq, mem_inter_iff, mem_preimage, hL, hR]
  constructor
  · rintro ⟨x, hx, hy⟩
    change x.val = X z at hx
    change (splitFin p q).symm ((f ⟨_, x.property.1⟩).val,
      (g ⟨_, x.property.2⟩).val) = Y z at hy
    have hout := congrArg (splitFin p q) hy
    rw [ContinuousLinearEquiv.apply_symm_apply] at hout
    exact ⟨⟨⟨firstBlock n m x.val, x.property.1⟩, congrArg (firstBlock n m) hx,
      congrArg Prod.fst hout⟩, ⟨⟨secondBlock n m x.val, x.property.2⟩,
      congrArg (secondBlock n m) hx, congrArg Prod.snd hout⟩⟩
  · rintro ⟨⟨a, ha, haf⟩, ⟨b, hb, hbg⟩⟩
    have hm : firstBlock n m (X z) ∈ M := ha ▸ a.property
    have hn : secondBlock n m (X z) ∈ N := hb ▸ b.property
    refine ⟨⟨X z, ⟨hm, hn⟩⟩, rfl, ?_⟩
    have ha' : a = ⟨firstBlock n m (X z), hm⟩ := Subtype.ext ha
    have hb' : b = ⟨secondBlock n m (X z), hn⟩ := Subtype.ext hb
    change (splitFin p q).symm
      ((f ⟨firstBlock n m (X z), hm⟩).val, (g ⟨secondBlock n m (X z), hn⟩).val) = Y z
    exact (congrArg (splitFin p q).symm
      (Prod.ext ((congrArg (fun x : M => (f x).val) ha').symm.trans haf)
        ((congrArg (fun x : N => (g x).val) hb').symm.trans hbg))).trans
          ((splitFin p q).symm_apply_apply _)

theorem nashProducts : Specs.GEO13_D01_01.Products := by
  intro n m p q M N P Q f g hf hg
  have hD := affineNash_cartesian hf.1 hg.1
  have hT := affineNash_cartesian hf.2.1 hg.2.1
  exact ⟨hD, hT, analyticMap_of_localExtension hD.1 hT.1
    (hf.2.2.1.localExtension.cartesian hg.2.2.1.localExtension),
    semialgebraic_graph_cartesian hf.2.2.2 hg.2.2.2⟩

end
end JointGeometry.Nash
