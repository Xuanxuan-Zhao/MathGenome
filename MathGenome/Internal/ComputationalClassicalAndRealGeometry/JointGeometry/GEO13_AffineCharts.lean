import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_AffineCharts
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_AffineCotangent
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_AnalyticInverse
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_D01_01
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Algebra.MvPolynomial.Funext
import Batteries.Tactic.OpenPrivate

open Set MvPolynomial Filter
open JointGeometry.Nash

namespace JointGeometry.RealAffine

noncomputable section

open private gradient grad_mul grad_X grad_C finrank_localCotangent
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_AffineCotangent
open AffineCotangent

private def evalDerivative {n : ℕ} (v : Point n) : Point n →L[ℝ] ℝ :=
  ∑ i, v i • ContinuousLinearMap.proj i

@[simp] private theorem evalDerivative_apply {n : ℕ} (v w : Point n) :
    evalDerivative v w = ∑ i, v i * w i := by
  simp [evalDerivative, smul_eq_mul]

private theorem evalDerivative_add {n : ℕ} (v w : Point n) :
    evalDerivative (v + w) = evalDerivative v + evalDerivative w := by
  ext u
  simp [add_mul, Finset.sum_add_distrib]

private theorem evalDerivative_smul {n : ℕ} (a : ℝ) (v : Point n) :
    evalDerivative (a • v) = a • evalDerivative v := by
  ext u
  simp [Finset.mul_sum, mul_assoc, smul_eq_mul]

private theorem eval_hasFDerivAt {n : ℕ} (p : Poly n) (x : Point n) :
    HasFDerivAt (fun y => eval y p) (evalDerivative (gradient x p)) x := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a =>
    simpa [grad_C, evalDerivative] using (hasFDerivAt_const (x := x) a)
  | add p q hp hq =>
    rw [map_add, evalDerivative_add]
    convert HasFDerivAt.add hp hq using 1
    funext y
    exact map_add (eval y) p q
  | mul_X p i hp =>
    have hi : HasFDerivAt (fun y : Point n => y i) (ContinuousLinearMap.proj i) x :=
      (ContinuousLinearMap.proj i : Point n →L[ℝ] ℝ).hasFDerivAt
    have he : evalDerivative (Pi.single i (1 : ℝ) : Point n) = ContinuousLinearMap.proj i := by
      ext u
      simp [Pi.single_apply, Finset.sum_ite_eq']
    rw [grad_mul, evalDerivative_add, evalDerivative_smul, evalDerivative_smul, grad_X, he, eval_X]
    convert HasFDerivAt.mul hp hi using 1
    funext y
    simp

private def polynomialDerivative {n k : ℕ} (p : Fin k → Poly n) (x : Euclidean n) :
    Euclidean n →L[ℝ] Euclidean k :=
  (coordinates k).symm.toContinuousLinearMap.comp
    ((ContinuousLinearMap.pi (fun i => evalDerivative (gradient (coordinates n x) (p i)))).comp
      (coordinates n).toContinuousLinearMap)

private theorem polynomialMap_hasFDerivAt {n k : ℕ} (p : Fin k → Poly n) (x : Euclidean n) :
    HasFDerivAt (polynomialMap p) (polynomialDerivative p x) x :=
  (coordinates k).symm.toContinuousLinearMap.hasFDerivAt.comp x
    (hasFDerivAt_pi.mpr fun i =>
      (eval_hasFDerivAt (p i) (coordinates n x)).comp x
        (coordinates n).toContinuousLinearMap.hasFDerivAt)

private theorem polynomialMap_analytic {n k : ℕ} (p : Fin k → Poly n) (x : Euclidean n) :
    AnalyticAt ℝ (polynomialMap p) x :=
  ((coordinates k).symm.toContinuousLinearMap.analyticAt _).comp
    (analyticAt_pi_iff.mpr fun i =>
      AnalyticAt.aeval_mvPolynomial
        (fun j => ((ContinuousLinearMap.proj j).comp (coordinates n).toContinuousLinearMap).analyticAt x)
        (p i))

private theorem polynomialMap_eq_zero {n k : ℕ} (p : Fin k → Poly n) (x : Euclidean n) :
    polynomialMap p x = 0 ↔ ∀ i, eval (coordinates n x) (p i) = 0 := by
  simp [polynomialMap, funext_iff]

private theorem polynomialDerivative_surjective {n k : ℕ} (p : Fin k → Poly n)
    (x : Euclidean n) (h : LinearIndependent ℝ fun i => gradient (coordinates n x) (p i)) :
    Function.Surjective (polynomialDerivative p x) := by
  let M : Matrix (Fin k) (Fin n) ℝ := fun i => gradient (coordinates n x) (p i)
  have hM : Function.Surjective M.mulVec := LinearIndependent.mulVec_surjective h
  have h : (fun y => (ContinuousLinearMap.pi (fun i =>
      evalDerivative (gradient (coordinates n x) (p i)))) ((coordinates n) y)) =
      (fun y => M.mulVec (coordinates n y)) := by
    funext y i
    exact evalDerivative_apply _ _
  apply (coordinates k).symm.surjective.comp
  change Function.Surjective (fun y => (ContinuousLinearMap.pi (fun i =>
    evalDerivative (gradient (coordinates n x) (p i)))) ((coordinates n) y))
  rw [h]
  exact hM.comp (coordinates n).surjective

private theorem eq_zero_near_of_local_generators {n k : ℕ} {X : Set (Point n)}
    (hX : isAlgebraic X) (x : X) (p : Fin k → vanishingIdeal X)
    (hgen : let L := localRingAt (MvPolynomial.aeval x.val)
      Ideal.map (algebraMap (Poly n) L) (vanishingIdeal X) =
        Ideal.span (range fun i => algebraMap (Poly n) L (p i).val)) :
    ∃ U : Set (Euclidean n), IsOpen U ∧ (coordinates n).symm x.val ∈ U ∧
      ∀ z ∈ U, z ∈ (coordinates n) ⁻¹' X ↔ polynomialMap (fun i => (p i).val) z = 0 := by
  classical
  let I := vanishingIdeal X
  let J := Ideal.span (range fun i => (p i).val)
  let m := pointIdeal (MvPolynomial.aeval x.val)
  let L := localRingAt (MvPolynomial.aeval x.val)
  obtain ⟨t, ht⟩ := (IsNoetherian.noetherian I)
  have hmap : Ideal.map (algebraMap (Poly n) L) I = Ideal.map (algebraMap (Poly n) L) J := by
    dsimp only [J]
    rw [Ideal.map_span, ← range_comp]
    exact hgen
  have hden (a : t) : ∃ q : Poly n, eval x.val q ≠ 0 ∧ q * a.val ∈ J := by
    have ha : a.val ∈ I := ht ▸ Ideal.subset_span a.property
    have hmem := Ideal.mem_map_of_mem (algebraMap (Poly n) L) ha
    rw [hmap] at hmem
    exact (IsLocalization.algebraMap_mem_map_algebraMap_iff m.primeCompl L J a.val).mp hmem
  choose q hq hj using hden
  let Q : Poly n := ∏ a : t, q a
  let U := {z : Euclidean n | eval (coordinates n z) Q ≠ 0}
  have hQ : Continuous (fun z : Euclidean n => eval (coordinates n z) Q) :=
    continuousOn_univ.mp (AnalyticOnNhd.eval_continuousLinearMap
      (coordinates n).toContinuousLinearMap Q).continuousOn
  refine ⟨U, isOpen_ne.preimage hQ, ?_, ?_⟩
  · change eval (coordinates n ((coordinates n).symm x.val)) Q ≠ 0
    rw [ContinuousLinearEquiv.apply_symm_apply]
    dsimp only [Q]
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun a _ => hq a
  · intro z hz
    rw [polynomialMap_eq_zero]
    constructor
    · intro hzX i
      exact mem_vanishingIdeal.mp (p i).property _ hzX
    · intro hp
      let E := eval (coordinates n z)
      have hJ : J ≤ RingHom.ker E :=
        Ideal.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact hp i)
      have hI : I ≤ RingHom.ker E := by
        rw [← ht]
        apply Ideal.span_le.mpr
        intro a ha
        have hqa : E (q ⟨a, ha⟩) ≠ 0 := by
          change E (∏ b : t, q b) ≠ 0 at hz
          rw [map_prod] at hz
          exact Finset.prod_ne_zero_iff.mp hz ⟨a, ha⟩ (Finset.mem_univ _)
        have h := hJ (hj ⟨a, ha⟩)
        change E (q ⟨a, ha⟩ * a) = 0 at h
        exact (mul_eq_zero.mp ((map_mul E _ _).symm.trans h)).resolve_left hqa
      change coordinates n z ∈ X
      rw [← zariskiClosure_eq hX]
      exact fun a ha => hI ha

private theorem implicitGraph {n d k : ℕ} {X : Set (Point n)}
    (x : X) (s : Euclidean n ≃L[ℝ] (Euclidean d × Euclidean k))
    (p : Fin k → Poly n) {U : Set (Euclidean n)}
    (hU : IsOpen U) (hx : (coordinates n).symm x.val ∈ U)
    (hX : ∀ z ∈ U, z ∈ (coordinates n) ⁻¹' X ↔ polynomialMap p z = 0)
    {B : Euclidean k ≃L[ℝ] Euclidean k}
    (hB : HasFDerivAt (fun b => polynomialMap p (s.symm ((s ((coordinates n).symm x.val)).1, b)))
      (B : Euclidean k →L[ℝ] Euclidean k) (s ((coordinates n).symm x.val)).2) :
    ∃ c : AnalyticGraphChart ((coordinates n) ⁻¹' X) d k,
      c.split = s ∧ (coordinates n).symm x.val ∈ c.ambient := by
  let z := (coordinates n).symm x.val
  let u := s z
  let F := polynomialMap p ∘ s.symm
  have hz : z ∈ (coordinates n) ⁻¹' X := by
    change coordinates n z ∈ X
    simp [z, x.property]
  have hF : AnalyticOnNhd ℝ F (s.symm ⁻¹' U) := fun v _ =>
    (polynomialMap_analytic p _).comp (s.symm.toContinuousLinearMap.analyticAt v)
  have hu : u ∈ s.symm ⁻¹' U := by simpa [u, mem_preimage] using hx
  have hzero : F u = 0 := by simpa [F, u] using (hX z hx).mp hz
  obtain ⟨V, W, g, hV, hW, ha, hb, hsub, _, hg, hgw, heq⟩ :=
    JointGeometry.analyticImplicit (hU.preimage s.symm.continuous)
      (show (u.1, u.2) ∈ s.symm ⁻¹' U from hu) hF
      (show F (u.1, u.2) = 0 from hzero) hB
  refine ⟨⟨s, s ⁻¹' (V ×ˢ W), (hV.prod hW).preimage s.continuous, V, hV, g, hg, ?_⟩,
    rfl, ⟨ha, hb⟩⟩
  ext y
  constructor
  · rintro ⟨hy, hyVW⟩
    have hyU : y ∈ U := by simpa using hsub hyVW
    have hFy : F (s y) = 0 := by simpa [F] using (hX y hyU).mp hy
    refine ⟨(s y).1, hyVW.1, ?_⟩
    change s.symm ((s y).1, g (s y).1) = y
    rw [← (heq _ hyVW.1 _ hyVW.2).mp hFy]
    exact s.symm_apply_apply y
  · rintro ⟨a, ha', rfl⟩
    have hav : (a, g a) ∈ V ×ˢ W := ⟨ha', hgw ha'⟩
    refine ⟨(hX _ (hsub hav)).mpr ((heq _ ha' _ hav.2).mpr rfl), ?_⟩
    simpa only [mem_preimage, ContinuousLinearEquiv.apply_symm_apply] using hav

private theorem exists_normal_split {n k : ℕ} (D : Euclidean n →L[ℝ] Euclidean k)
    (hD : Function.Surjective D) :
    ∃ s : Euclidean n ≃L[ℝ] (Euclidean (n - k) × Euclidean k),
      ∀ a b, D (s.symm (a, b)) = b := by
  let L := D.toLinearMap
  let K := LinearMap.ker L
  have htop : LinearMap.range L = ⊤ := LinearMap.range_eq_top.mpr hD
  obtain ⟨R, hR⟩ := L.exists_rightInverse_of_surjective htop
  have hright (b : Euclidean k) : L (R b) = b := DFunLike.congr_fun hR b
  have hr := L.finrank_range_add_finrank_ker
  rw [htop, finrank_top] at hr
  have hdim : Module.finrank ℝ K = n - k := by
    simp only [finrank_euclideanSpace_fin] at hr
    change Module.finrank ℝ (LinearMap.ker L) = _
    omega
  let e : Euclidean (n - k) ≃L[ℝ] K :=
    ContinuousLinearEquiv.ofFinrankEq (by simpa using hdim.symm)
  let A : K × Euclidean k →ₗ[ℝ] Euclidean n := K.subtype.coprod R
  have hA (a : K × Euclidean k) : L (A a) = a.2 := by
    change L (a.1.val + R a.2) = a.2
    rw [map_add, hright, LinearMap.mem_ker.mp a.1.property, zero_add]
  have hAb : Function.Bijective A := by
    constructor
    · intro a b hab
      have h₂ : a.2 = b.2 := by simpa only [hA] using congrArg L hab
      change a.1.val + R a.2 = b.1.val + R b.2 at hab
      rw [h₂] at hab
      exact Prod.ext (Subtype.ext (add_right_cancel hab)) h₂
    · intro v
      let a : K := ⟨v - R (L v), LinearMap.mem_ker.mpr (by rw [map_sub, hright, sub_self])⟩
      exact ⟨(a, L v), by simp [A, a]⟩
  let T := (LinearEquiv.ofBijective A hAb).toContinuousLinearEquiv
  let s := ((e.prodCongr (ContinuousLinearEquiv.refl ℝ (Euclidean k))).trans T).symm
  exact ⟨s, fun a b => hA (e a, b)⟩

theorem regularGraphChart : Specs.JointGeometry.AffineCharts.RegularGraphChart := by
  intro n X x hX hreg
  let k := jacobianRank (vanishingIdeal X) x.val
  let d := n - k
  have hk : k ≤ n := by
    simpa [k, Specs.JointGeometry.RealAffine.jacobianRank] using
      (jacobianRows (vanishingIdeal X) x.val).finrank_le
  have hd : localDimension (evalPoint x) = (d : WithBot ℕ∞) := by
    have h : (k : WithBot ℕ∞) + localDimension (evalPoint x) = (n : WithBot ℕ∞) := hreg
    have h' : k + d = n := by omega
    apply ENat.WithBot.natCast_add_cancel.mp
    exact h.trans (by exact_mod_cast h'.symm)
  have hregular := (regularRealLocusCriterion x).mpr hreg
  obtain ⟨f, hf, hli⟩ :=
    independentLocalEquations (vanishingIdeal X) x.val (subset_zariskiClosure x.property) hregular
  let p : Fin k → Poly n := fun i => (f i).val
  obtain ⟨U, hU, hx, hXU⟩ := eq_zero_near_of_local_generators hX x f hf
  let z := (coordinates n).symm x.val
  let D := polynomialDerivative p z
  have hD : Function.Surjective D := polynomialDerivative_surjective p z (by
    rw [show coordinates n z = x.val from (coordinates n).apply_symm_apply _]
    exact hli)
  obtain ⟨s, hs⟩ := exists_normal_split D hD
  have hB : HasFDerivAt (fun b => polynomialMap p (s.symm ((s z).1, b)))
      (ContinuousLinearMap.id ℝ _) (s z).2 := by
    have h₁ := s.symm.toContinuousLinearMap.hasFDerivAt.comp (s z).2
      (hasFDerivAt_prodMk_right (s z).1 (s z).2)
    have h₂ : HasFDerivAt (polynomialMap p) (polynomialDerivative p z)
        ((s.symm ∘ fun b => ((s z).1, b)) (s z).2) := by
      simpa only [Function.comp_apply, Prod.mk.eta, ContinuousLinearEquiv.symm_apply_apply]
        using polynomialMap_hasFDerivAt p z
    have h := h₂.comp (s z).2 h₁
    change HasFDerivAt (polynomialMap p ∘ s.symm ∘ fun b => ((s z).1, b)) _ _
    convert h using 1
    apply ContinuousLinearMap.ext
    intro b
    exact (hs 0 b).symm
  obtain ⟨c, _, hc⟩ := implicitGraph x s p hU hx hXU
    (B := ContinuousLinearEquiv.refl ℝ _) hB
  exact ⟨d, k, hd, c, hc⟩

open private semialgebraic_inter semialgebraic_ball semialgebraic_sign
  linearMap_polynomial polynomial_graph semialgebraic_range embedded_open
  analyticMap_of_localExtension from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_D01_01

private theorem algebraic_semialgebraic {n : ℕ} {X : Set (Point n)} (hX : isAlgebraic X) :
    IsSemialgebraic ((coordinates n) ⁻¹' X) := by
  classical
  obtain ⟨t, ht⟩ := IsNoetherian.noetherian (vanishingIdeal X)
  let f : Fin t.card ≃ t := (Finset.equivFin t).symm
  have hEq : coordinates n '' ((coordinates n) ⁻¹' X) =
      ⋂ i, {y | eval y (f i).val = 0} := by
    rw [image_preimage_eq _ (coordinates n).surjective]
    ext y
    simp only [mem_iInter, mem_ofPred_eq]
    constructor
    · intro hy i
      exact mem_vanishingIdeal.mp (ht ▸ Ideal.subset_span (f i).property) y hy
    · intro hy
      rw [← zariskiClosure_eq hX]
      have hle : vanishingIdeal X ≤ RingHom.ker (eval y) := by
        rw [← ht]
        apply Ideal.span_le.mpr
        intro p hp
        obtain ⟨i, hi⟩ := f.surjective ⟨p, hp⟩
        change eval y p = 0
        simpa [hi] using hy i
      exact fun p hp => hle hp
  unfold IsSemialgebraic
  rw [hEq]
  apply (GEO13_C01_06.semialgebraic_finiteBoolean (RingHom.id ℝ) _ ?_).1
  intro i
  have h := semialgebraic_sign (f i).val .zero
  unfold IsSemialgebraic at h
  change OrderedRing.IsSemialgebraic (coordinates n ''
    ((coordinates n) ⁻¹' {y | eval y (f i).val = 0})) at h
  rwa [image_preimage_eq _ (coordinates n).surjective] at h

theorem regularNashChart : Specs.JointGeometry.AffineCharts.RegularNashChart := by
  intro n X x hX hreg
  let M := (coordinates n) ⁻¹' X
  let z := (coordinates n).symm x.val
  obtain ⟨d, k, hd, c, hc⟩ := regularGraphChart x hX hreg
  obtain ⟨r, hr, hsmall⟩ := Metric.isOpen_iff.mp c.isOpen_ambient z hc
  let U := Metric.ball z r
  let L : Euclidean n →L[ℝ] Euclidean d :=
    (ContinuousLinearMap.fst ℝ _ _).comp c.split.toContinuousLinearMap
  let G := fun a => c.split.symm (a, c.height a)
  let V := c.base ∩ G ⁻¹' U
  have hG : AnalyticOnNhd ℝ G c.base := fun a ha =>
    (c.split.symm.toContinuousLinearMap.analyticAt _).comp
      (analyticAt_id.prod (c.analytic_height a ha))
  have hV : IsOpen V := hG.continuousOn.isOpen_inter_preimage c.isOpen_base Metric.isOpen_ball
  have hLG (a : Euclidean d) : L (G a) = a := by simp [L, G]
  have hgraph : M ∩ U = G '' V := by
    calc
      M ∩ U = (M ∩ c.ambient) ∩ U := by
        ext y
        exact ⟨fun h => ⟨⟨h.1, hsmall h.2⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩
      _ = G '' V := by
        rw [c.eq_graph]
        exact (image_inter_preimage G c.base U).symm
  have hGL (a : Euclidean n) (ha : a ∈ M ∩ U) : L a ∈ V ∧ G (L a) = a := by
    rw [hgraph] at ha
    obtain ⟨b, hb, rfl⟩ := ha
    simp [hLG, hb]
  let e : (M ∩ U : Set (Euclidean n)) ≃ V :=
    { toFun := fun a => ⟨L a, (hGL a a.property).1⟩
      invFun := fun b => ⟨G b, hgraph.symm ▸ mem_image_of_mem G b.property⟩
      left_inv := fun a => Subtype.ext (hGL a a.property).2
      right_inv := fun b => Subtype.ext (hLG b) }
  have hMU : IsSemialgebraic (M ∩ U) :=
    semialgebraic_inter (algebraic_semialgebraic hX) (semialgebraic_ball z hr)
  have hMe : IsEmbeddedAnalyticManifold (M ∩ U) := by
    let c' : AnalyticGraphChart (M ∩ U) d k :=
      ⟨c.split, univ, isOpen_univ, V, hV, c.height,
        c.analytic_height.mono inter_subset_left, by simpa [G] using hgraph⟩
    exact fun _ => ⟨d, k, c', trivial⟩
  have hVe := embedded_open hV
  obtain ⟨p, hp⟩ := linearMap_polynomial L
  have hpV : MapsTo (polynomialMap p) (M ∩ U) V := by
    rw [hp]
    exact fun a ha => (hGL a ha).1
  have hpoly : (fun a : (M ∩ U : Set (Euclidean n)) =>
      (⟨polynomialMap p a.val, hpV a.property⟩ : V)) = (e : _ → _) :=
    funext fun a => Subtype.ext (congrFun hp a.val)
  have heGraph : HasSemialgebraicGraph e := hpoly ▸ polynomial_graph p hpV hMU
  have hVs : IsSemialgebraic V := by
    have h : (range fun a => (e a).val) = V := by
      ext b
      exact ⟨fun ⟨a, ha⟩ => ha ▸ (e a).property,
        fun hb => ⟨e.symm ⟨b, hb⟩, congrArg Subtype.val (e.apply_symm_apply ⟨b, hb⟩)⟩⟩
    exact h ▸ semialgebraic_range heGraph
  have he : IsNashMap e := nashPolynomialRestrictions p hpV ⟨hMe, hMU⟩ ⟨hVe, hVs⟩ |> (hpoly ▸ ·)
  have hinv : IsAnalyticMap e.symm :=
    analyticMap_of_localExtension hVe hMe fun b =>
      ⟨c.base, G, c.isOpen_base, b.property.1, hG, fun _ _ => rfl⟩
  exact ⟨d, r, V, hd, hr, hV, hVs, e, he, nashInverses e he hinv⟩

private theorem graphIdeal_isPrime {n d : ℕ} (G : Euclidean d → Euclidean n)
    {V : Set (Euclidean d)} (hV : IsOpen V) (hC : IsPreconnected V)
    (hVne : V.Nonempty) (hG : AnalyticOnNhd ℝ G V) :
    (vanishingIdeal (coordinates n '' (G '' V))).IsPrime := by
  have hmem (p : Poly n) :
      p ∈ vanishingIdeal (coordinates n '' (G '' V)) ↔
        ∀ a ∈ V, eval (coordinates n (G a)) p = 0 := by
    simp only [mem_vanishingIdeal, forall_mem_image]
  refine ⟨?_, ?_⟩
  · obtain ⟨a, ha⟩ := hVne
    intro h
    have hone := (hmem 1).mp (h ▸ (show (1 : Poly n) ∈ (⊤ : Ideal (Poly n)) from trivial)) a ha
    simp at hone
  · intro p q hpq
    by_cases hp : p ∈ vanishingIdeal (coordinates n '' (G '' V))
    · exact Or.inl hp
    · right
      rw [hmem] at hp ⊢
      push Not at hp
      obtain ⟨a, ha, hpa⟩ := hp
      have han (f : Poly n) : AnalyticOnNhd ℝ (fun b => eval (coordinates n (G b)) f) V :=
        (AnalyticOnNhd.eval_continuousLinearMap (coordinates n).toContinuousLinearMap f).comp
          hG (mapsTo_univ _ _)
      have hpne : ∀ᶠ b in nhds a, eval (coordinates n (G b)) p ≠ 0 :=
        (han p a ha).continuousAt.eventually_ne hpa
      apply (han q).eqOn_of_preconnected_of_eventuallyEq (fun _ _ => analyticAt_const) hC ha
      filter_upwards [hpne, hV.mem_nhds ha] with b hb hbV
      exact (mul_eq_zero.mp (by simpa only [map_mul] using (hmem (p * q)).mp hpq b hbV)).resolve_left hb

private theorem eval_open_injective {d : ℕ} {V : Set (Euclidean d)}
    (hV : IsOpen V) (hVne : V.Nonempty) {p : Poly d}
    (hp : ∀ a ∈ V, eval (coordinates d a) p = 0) : p = 0 := by
  obtain ⟨a, ha⟩ := hVne
  have han := AnalyticOnNhd.eval_continuousLinearMap (coordinates d).toContinuousLinearMap p
  have h : (fun b : Euclidean d => eval (coordinates d b) p) = fun _ => 0 :=
    han.eq_of_eventuallyEq (fun _ _ => analyticAt_const) (Filter.mem_of_superset (hV.mem_nhds ha) fun b hb => hp b hb)
  apply MvPolynomial.funext
  intro y
  simpa using congrFun h ((coordinates d).symm y)

private theorem localDimension_mono {n : ℕ} {Y X : Set (Point n)} (hYX : Y ⊆ X)
    (x : Y) :
    localDimension (evalPoint x) ≤ localDimension (evalPoint (⟨x.val, hYX x.property⟩ : X)) := by
  let x' : X := ⟨x.val, hYX x.property⟩
  have hle : vanishingIdeal X ≤ vanishingIdeal Y :=
    fun p hp => mem_vanishingIdeal.mpr fun y hy => mem_vanishingIdeal.mp hp y (hYX hy)
  let f : coordRing X →+* coordRing Y := Ideal.Quotient.factor hle
  have hf : Function.Surjective f := by
    intro y
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact ⟨Ideal.Quotient.mk _ p, rfl⟩
  let m := pointIdeal (evalPoint x')
  let m' := pointIdeal (evalPoint x)
  have hm : m = m'.comap f := by
    ext y
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective y
    rfl
  have hmap : m.primeCompl.map f = m'.primeCompl := by
    ext b
    change (∃ a, a ∈ m.primeCompl ∧ f a = b) ↔ b ∈ m'.primeCompl
    simp only [Ideal.mem_primeCompl_iff, hm, Ideal.mem_comap]
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ha
    · intro hb
      obtain ⟨a, rfl⟩ := hf b
      exact ⟨a, hb, rfl⟩
  let : IsLocalization (m.primeCompl.map f) (localRingAt (evalPoint x)) :=
    hmap.symm ▸ (inferInstance : IsLocalization m'.primeCompl (localRingAt (evalPoint x)))
  exact ringKrullDim_le_of_surjective _
    (IsLocalization.map_surjective_of_surjective m.primeCompl (localRingAt (evalPoint x'))
      (localRingAt (evalPoint x)) hf)

/-- A connected analytic graph patch gives a prime quotient through the
point. The open projection gives algebraically independent coordinates. -/
private theorem graph_dimension_le {n d k : ℕ} {X : Set (Point n)}
    (x : X) (c : AnalyticGraphChart ((coordinates n) ⁻¹' X) d k)
    (hx : (coordinates n).symm x.val ∈ c.ambient) :
    (d : WithBot ℕ∞) ≤ localDimension (evalPoint x) := by
  let z := (coordinates n).symm x.val
  let a := (c.split z).1
  let G := fun b => c.split.symm (b, c.height b)
  have hz : z ∈ (coordinates n) ⁻¹' X ∩ c.ambient := ⟨by simp [z, x.property], hx⟩
  rw [c.eq_graph] at hz
  have ha : a ∈ c.base ∧ G a = z := by
    obtain ⟨b, hb, hz⟩ := hz
    have hab : a = b := by simp [a, ← hz]
    exact ⟨hab ▸ hb, hab.symm ▸ hz⟩
  obtain ⟨r, hr, hsmall⟩ := Metric.isOpen_iff.mp c.isOpen_base a ha.1
  let V := Metric.ball a r
  let Y := coordinates n '' (G '' V)
  have hV : IsOpen V := Metric.isOpen_ball
  have haV : a ∈ V := Metric.mem_ball_self hr
  have hG : AnalyticOnNhd ℝ G V := fun b hb =>
    (c.split.symm.toContinuousLinearMap.analyticAt _).comp
      (analyticAt_id.prod (c.analytic_height b (hsmall hb)))
  have hYX : Y ⊆ X := by
    rintro _ ⟨_, ⟨b, hb, rfl⟩, rfl⟩
    have hm : G b ∈ (coordinates n) ⁻¹' X ∩ c.ambient :=
      c.eq_graph.symm ▸ mem_image_of_mem G (hsmall hb)
    exact hm.1
  let y : Y := ⟨x.val, ⟨z, ⟨a, haV, ha.2⟩, (coordinates n).apply_symm_apply _⟩⟩
  have : (vanishingIdeal Y).IsPrime :=
    graphIdeal_isPrime G hV (convex_ball a r).isPreconnected ⟨a, haV⟩ hG
  have : IsDomain (coordRing Y) := Ideal.Quotient.isDomain _
  let L : Euclidean n →L[ℝ] Euclidean d :=
    (ContinuousLinearMap.fst ℝ _ _).comp c.split.toContinuousLinearMap
  obtain ⟨p, hp⟩ := linearMap_polynomial L
  let f : Poly d →ₐ[ℝ] coordRing Y :=
    (Ideal.Quotient.mkₐ ℝ (vanishingIdeal Y)).comp (aeval p)
  have hf : Function.Injective f := by
    apply (injective_iff_map_eq_zero f).mpr
    intro q hq
    apply eval_open_injective hV ⟨a, haV⟩
    intro b hb
    have hbY : coordinates n (G b) ∈ Y :=
      mem_image_of_mem _ (mem_image_of_mem _ hb)
    have hzq : eval (coordinates n (G b)) (aeval p q) = 0 :=
      mem_vanishingIdeal.mp (Ideal.Quotient.eq_zero_iff_mem.mp hq) _ hbY
    have hpval : (fun i => eval (coordinates n (G b)) (p i)) = coordinates d b := by
      have hpb := congrArg (coordinates d) (congrFun hp (G b))
      simpa [polynomialMap, L, G] using hpb
    have heval : eval (coordinates n (G b)) (aeval p q) = eval (coordinates d b) q := by
      change (aeval (coordinates n (G b))) (aeval p q) = aeval (coordinates d b) q
      rw [MvPolynomial.comp_aeval_apply]
      exact congrArg (fun v => aeval v q) hpval
    exact heval.symm.trans hzq
  have htr := trdeg_le_of_injective
    ((IsScalarTower.toAlgHom ℝ (coordRing Y) (FractionRing (coordRing Y))).comp f)
    ((IsFractionRing.injective (coordRing Y) (FractionRing (coordRing Y))).comp hf)
  have hdim : (d : WithBot ℕ∞) ≤ localDimension (evalPoint y) := by
    have heq : localDimension (evalPoint y) = ringKrullDim (coordRing Y) :=
      dimensionAtRealPoint (coordRing Y) (evalPoint y)
    have hkd : ringKrullDim (coordRing Y) =
        ((Algebra.trdeg ℝ (FractionRing (coordRing Y))).toENat : WithBot ℕ∞) :=
      SchemeFoundations.AffineDimensionHeight.domain_dimension ℝ (coordRing Y)
    rw [heq, hkd]
    apply WithBot.coe_le_coe.mpr
    simpa [MvPolynomial.trdeg_of_isDomain] using Cardinal.toENat.monotone' htr
  exact hdim.trans (localDimension_mono hYX y)

/-- The cotangent dimension gives the upper bound on local dimension at every real point. -/
private theorem localDimension_le_codimension {n : ℕ} {X : Set (Point n)} (x : X) :
    localDimension (evalPoint x) ≤
      ((n - jacobianRank (vanishingIdeal X) x.val : ℕ) : WithBot ℕ∞) := by
  let I := vanishingIdeal X
  let A := localRingAt (evalPoint x)
  let J := jacobianRows I x.val
  obtain ⟨e, _⟩ := cotangentComparison I x.val (subset_zariskiClosure x.property)
  have he : Module.finrank ℝ (IsLocalRing.CotangentSpace A) = Module.finrank ℝ (Point n ⧸ J) :=
    e.finrank_eq.symm
  have h : Module.finrank ℝ (Point n ⧸ J) + Module.finrank ℝ J = n := by
    simpa only [Module.finrank_fin_fun] using J.finrank_quotient_add_finrank
  have hnat : Module.finrank ℝ (Point n ⧸ J) = n - jacobianRank I x.val := by
    change Module.finrank ℝ (Point n ⧸ J) = n - Module.finrank ℝ J
    omega
  change ringKrullDim A ≤ _
  calc
    _ ≤ ((IsLocalRing.maximalIdeal A).spanFinrank : WithBot ℕ∞) :=
      ringKrullDim_le_spanFinrank_maximalIdeal A
    _ = _ := by
      rw [IsLocalRing.spanFinrank_maximalIdeal_eq_finrank_cotangentSpace,
        finrank_localCotangent (evalPoint x), he, hnat]

theorem fullRankLocalEquations : Specs.JointGeometry.AffineCharts.FullRankLocalEquations := by
  intro n d k X x s p q U B _hX hq hqp hU hx hzero hB
  let z := (coordinates n).symm x.val
  let D := polynomialDerivative p z
  obtain ⟨c, _, hc⟩ := implicitGraph x s p hU hx hzero hB
  have hlo := graph_dimension_le x c hc
  have hDx : Function.Surjective D := by
    let a := s z
    have h₁ := s.symm.toContinuousLinearMap.hasFDerivAt.comp a.2
      (hasFDerivAt_prodMk_right a.1 a.2)
    have h₂ : HasFDerivAt (polynomialMap p) D ((s.symm ∘ fun b => (a.1, b)) a.2) := by
      simpa only [Function.comp_apply, Prod.mk.eta, a, ContinuousLinearEquiv.symm_apply_apply]
        using polynomialMap_hasFDerivAt p z
    have hh := (h₂.comp a.2 h₁).unique hB
    intro y
    obtain ⟨b, rfl⟩ := B.surjective y
    refine ⟨s.symm (0, b), ?_⟩
    exact DFunLike.congr_fun hh b
  let M : Matrix (Fin k) (Fin n) ℝ := fun i => gradient x.val (p i)
  have hM : Function.Surjective M.mulVec := by
    intro v
    obtain ⟨w, hw⟩ := hDx ((coordinates k).symm v)
    refine ⟨coordinates n w, ?_⟩
    have h := congrArg (coordinates k) hw
    change coordinates k ((coordinates k).symm _) = _ at h
    rw [ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply] at h
    funext i
    change (∑ j, gradient x.val (p i) j * coordinates n w j) = v i
    have hi := congrFun h i
    change evalDerivative (gradient (coordinates n z) (p i)) (coordinates n w) = v i at hi
    rwa [evalDerivative_apply, show coordinates n z = x.val from (coordinates n).apply_symm_apply _] at hi
  have hrank : k ≤ jacobianRank (vanishingIdeal X) x.val := by
    have hMrank := Matrix.mulVec_surjective_iff_rank_eq_card.mp hM
    rw [Matrix.rank_eq_finrank_span_row, Fintype.card_fin] at hMrank
    rw [← hMrank]
    apply Submodule.finrank_mono
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    let J := jacobianRows (vanishingIdeal X) x.val
    have hrel : gradient x.val (q * p i) ∈ J := Submodule.subset_span ⟨⟨_, hqp i⟩, rfl⟩
    have hpi : eval x.val (p i) = 0 := (mul_eq_zero.mp (by
      simpa only [map_mul] using mem_vanishingIdeal.mp (hqp i) _ x.property)).resolve_left hq
    rw [grad_mul, hpi, zero_smul, add_zero] at hrel
    have hh := J.smul_mem (eval x.val q)⁻¹ hrel
    change gradient x.val (p i) ∈ J
    simpa [smul_smul, hq] using hh
  have hdk : n = d + k := by simpa using s.toLinearEquiv.finrank_eq
  have hnum : n - jacobianRank (vanishingIdeal X) x.val ≤ d := by omega
  have hup := (localDimension_le_codimension x).trans
    (show ((n - jacobianRank (vanishingIdeal X) x.val : ℕ) : WithBot ℕ∞) ≤
      (d : WithBot ℕ∞) by exact_mod_cast hnum)
  have hd := le_antisymm hup hlo
  have hnum' : d ≤ n - jacobianRank (vanishingIdeal X) x.val := by
    have h := hlo.trans (localDimension_le_codimension x)
    exact_mod_cast h
  have hkn : jacobianRank (vanishingIdeal X) x.val ≤ n := by
    simpa [Specs.JointGeometry.RealAffine.jacobianRank] using
      (jacobianRows (vanishingIdeal X) x.val).finrank_le
  have hk : jacobianRank (vanishingIdeal X) x.val = k := by omega
  refine ⟨hd, ?_⟩
  change (jacobianRank (vanishingIdeal X) x.val : WithBot ℕ∞) + localDimension (evalPoint x) = _
  rw [hd, hk, hdk, Nat.cast_add, add_comm]

open Specs.JointGeometry.AffineCharts (rationalEquationMap)

theorem fullRankRationalEquations : Specs.JointGeometry.AffineCharts.FullRankRationalEquations := by
  intro n d k X x s p q U B hX hq hp hU hx hEq hB
  let z := (coordinates n).symm x.val
  let den : Euclidean n → ℝ := fun w => eval (coordinates n w) q
  have hden : den z = eval x.val q := by simp [den, z]
  have hdenz : den z ≠ 0 := hden ▸ hq
  have hvanish : ∀ i, q * p i ∈ vanishingIdeal X := by
    intro i
    apply mem_vanishingIdeal.mpr
    intro w hw
    rw [map_mul]
    by_cases hwq : eval w q = 0
    · rw [hwq, zero_mul]
    · have hh := hp ⟨w, hw⟩ hwq
      have hv : polynomialMap p ((coordinates n).symm w) = 0 := by
        have hq' : den ((coordinates n).symm w) ≠ 0 := by simpa [den] using hwq
        exact (smul_eq_zero.mp hh).resolve_left (inv_ne_zero hq')
      have hh' := (polynomialMap_eq_zero p _).mp hv i
      simp only [ContinuousLinearEquiv.apply_symm_apply] at hh'
      rw [hh', mul_zero]
  have hA := AnalyticOnNhd.eval_continuousLinearMap (coordinates n).toContinuousLinearMap q
  let U' := U ∩ {w | den w ≠ 0}
  have hU' : IsOpen U' := hU.inter
    (isOpen_ne.preimage (continuousOn_univ.mp hA.continuousOn))
  have hEq' : ∀ w ∈ U', w ∈ (coordinates n) ⁻¹' X ↔ polynomialMap p w = 0 := by
    intro w hw
    rw [hEq w hw.1]
    exact ⟨fun h => (smul_eq_zero.mp h).resolve_left (inv_ne_zero hw.2),
      fun h => by simp [rationalEquationMap, h]⟩
  let a := s z
  let T : Euclidean k → Euclidean n := fun b => s.symm (a.1, b)
  have hT : T a.2 = z := s.symm_apply_apply z
  have hTa : AnalyticAt ℝ T a.2 :=
    (s.symm.toContinuousLinearMap.analyticAt _).comp (analyticAt_const.prod analyticAt_id)
  have hdenT : AnalyticAt ℝ (den ∘ T) a.2 := (hA (T a.2) (mem_univ _)).comp hTa
  have hzero : rationalEquationMap p q (T a.2) = 0 := by
    rw [hT]
    exact hp x hq
  let C : Euclidean k ≃L[ℝ] Euclidean k :=
    (LinearEquiv.smulOfNeZero ℝ (Euclidean k) (den z) hdenz).toContinuousLinearEquiv
  have hN : HasFDerivAt (fun b => polynomialMap p (T b))
      (B.trans C : Euclidean k →L[ℝ] Euclidean k) a.2 := by
    have hh := HasFDerivAt.smul hdenT.differentiableAt.hasFDerivAt hB
    change HasFDerivAt (fun b => den (T b) • rationalEquationMap p q (T b))
      (den (T a.2) • (B : Euclidean k →L[ℝ] Euclidean k) +
        (fderiv ℝ (den ∘ T) a.2).smulRight (rationalEquationMap p q (T a.2))) a.2 at hh
    rw [show den (T a.2) = den z by rw [hT], hzero,
      ContinuousLinearMap.smulRight_zero, add_zero] at hh
    have hcomp : (B.trans C : Euclidean k →L[ℝ] Euclidean k) =
        den z • (B : Euclidean k →L[ℝ] Euclidean k) := by
      apply ContinuousLinearMap.ext
      intro b
      rfl
    rw [hcomp]
    apply hh.congr_of_eventuallyEq
    have hn : ∀ᶠ b in nhds a.2, den (T b) ≠ 0 :=
      hdenT.continuousAt.eventually_ne (by simpa only [Function.comp_apply, hT] using hdenz)
    filter_upwards [hn] with b hb
    change polynomialMap p (T b) = den (T b) • ((den (T b))⁻¹ • polynomialMap p (T b))
    rw [smul_smul, mul_inv_cancel₀ hb, one_smul]
  exact fullRankLocalEquations x s p q U' (B.trans C) hX hq hvanish hU' ⟨hx, hdenz⟩ hEq' hN

theorem localRingChange : Specs.JointGeometry.AffineCharts.LocalRingChange := by
  intro n m X Y x y e
  rw [← regularRealLocusCriterion, ← regularRealLocusCriterion]
  refine ⟨ringKrullDim_eq_of_ringEquiv e, ?_⟩
  exact ⟨fun h => @IsRegularLocalRing.of_ringEquiv _ _ h _ _ e,
    fun h => @IsRegularLocalRing.of_ringEquiv _ _ h _ _ e.symm⟩

end
end JointGeometry.RealAffine
