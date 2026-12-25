import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_RemoveComponents
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_AffineCharts
import MathGenome.Internal.AlgebraCore.P103.Ch07.RegularDomain
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors

open Set MvPolynomial
open JointGeometry.Nash

namespace JointGeometry.RealAffine

noncomputable section

open private graph_dimension_le from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_AffineCharts

private def localPolynomial {n : ℕ} {X : Set (Point n)} (x : X) (p : Poly n) :
    localRingAt (evalPoint x) :=
  algebraMap (coordRing X) _ (Ideal.Quotient.mk (vanishingIdeal X) p)

/-- Restriction to a subset induces a surjection on the real local rings. -/
private theorem exists_localRestriction {n : ℕ} {X Y : Set (Point n)}
    (hYX : Y ⊆ X) (y : Y) :
    let x : X := ⟨y.val, hYX y.property⟩
    ∃ f : localRingAt (evalPoint x) →+* localRingAt (evalPoint y),
      Function.Surjective f ∧ ∀ p : Poly n, f (localPolynomial x p) = localPolynomial y p := by
  let x : X := ⟨y.val, hYX y.property⟩
  let m := pointIdeal (evalPoint x)
  let m' := pointIdeal (evalPoint y)
  have hI : vanishingIdeal X ≤ vanishingIdeal Y :=
    fun p hp => mem_vanishingIdeal.mpr fun z hz => mem_vanishingIdeal.mp hp z (hYX hz)
  let g : coordRing X →+* coordRing Y := Ideal.Quotient.factor hI
  have hg : Function.Surjective g := by
    intro a
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
    exact ⟨Ideal.Quotient.mk _ p, rfl⟩
  have hm : m = m'.comap g := by
    ext a
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
    rfl
  have hgM : m.primeCompl ≤ m'.primeCompl.comap g := by
    intro a ha
    change g a ∈ m'.primeCompl
    simpa only [Ideal.mem_primeCompl_iff, hm, Ideal.mem_comap] using ha
  have hmap : m.primeCompl.map g = m'.primeCompl := by
    ext b
    change (∃ a, a ∈ m.primeCompl ∧ g a = b) ↔ b ∈ m'.primeCompl
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact hgM ha
    · intro hb
      obtain ⟨a, rfl⟩ := hg b
      exact ⟨a, by simpa only [Ideal.mem_primeCompl_iff, hm, Ideal.mem_comap] using hb, rfl⟩
  let : IsLocalization (m.primeCompl.map g) (localRingAt (evalPoint y)) :=
    hmap.symm ▸ (inferInstance : IsLocalization m'.primeCompl (localRingAt (evalPoint y)))
  let f := IsLocalization.map (localRingAt (evalPoint y)) g hgM
    (S := localRingAt (evalPoint x))
  refine ⟨f, IsLocalization.map_surjective_of_surjective m.primeCompl _ _ hg, ?_⟩
  intro p
  exact DFunLike.congr_fun (IsLocalization.map_comp (S := localRingAt (evalPoint x)) hgM)
    (Ideal.Quotient.mk (vanishingIdeal X) p)

/-- Restriction to a relatively open piece through a regular point preserves
the local ring. The graph chart keeps the same open projection in dimension
`d`, so a nonzero kernel would force a strict dimension drop. -/
private theorem exists_localRestrictionEquiv {n : ℕ} {X Y : Set (Point n)}
    (hX : isAlgebraic X) (hYX : Y ⊆ X)
    (hY : IsOpen (Subtype.val ⁻¹' Y : Set X)) (y : Y) :
    let x : X := ⟨y.val, hYX y.property⟩
    isNonsingularAt x →
    ∃ f : localRingAt (evalPoint x) ≃+* localRingAt (evalPoint y),
      ∀ p : Poly n, f (localPolynomial x p) = localPolynomial y p := by
  let x : X := ⟨y.val, hYX y.property⟩
  change isNonsingularAt x →
    ∃ f : localRingAt (evalPoint x) ≃+* localRingAt (evalPoint y),
      ∀ p : Poly n, f (localPolynomial x p) = localPolynomial y p
  intro hx
  obtain ⟨d, k, hd, c, hc⟩ := regularGraphChart x hX hx
  obtain ⟨U, hU, hYU⟩ := isOpen_induced_iff.mp hY
  let G := fun a => c.split.symm (a, c.height a)
  let O := (coordinates n) ⁻¹' U
  have hO : IsOpen O := hU.preimage (coordinates n).continuous
  have hG : AnalyticOnNhd ℝ G c.base := fun a ha =>
    (c.split.symm.toContinuousLinearMap.analyticAt _).comp
      (analyticAt_id.prod (c.analytic_height a ha))
  have hloc : Y = X ∩ U := by
    ext z
    constructor
    · intro hz
      refine ⟨hYX hz, ?_⟩
      change (⟨z, hYX hz⟩ : X) ∈ Subtype.val ⁻¹' U
      rw [hYU]
      exact hz
    · rintro ⟨hzX, hzU⟩
      change (⟨z, hzX⟩ : X) ∈ Subtype.val ⁻¹' Y
      rw [← hYU]
      exact hzU
  let c' : AnalyticGraphChart ((coordinates n) ⁻¹' Y) d k :=
    { split := c.split
      ambient := c.ambient ∩ O
      isOpen_ambient := c.isOpen_ambient.inter hO
      base := c.base ∩ G ⁻¹' O
      isOpen_base := hG.continuousOn.isOpen_inter_preimage c.isOpen_base hO
      height := c.height
      analytic_height := c.analytic_height.mono inter_subset_left
      eq_graph := by
        change (coordinates n) ⁻¹' Y ∩ (c.ambient ∩ O) = G '' (c.base ∩ G ⁻¹' O)
        rw [image_inter_preimage, ← c.eq_graph, hloc]
        ext z
        simp only [mem_inter_iff, mem_preimage, O]
        tauto }
  have hyc : (coordinates n).symm y.val ∈ c'.ambient := by
    have hyU : y.val ∈ U := (show y.val ∈ X ∩ U from hloc ▸ y.property).2
    exact ⟨hc, by simpa [O] using hyU⟩
  have hdim := graph_dimension_le y c' hyc
  obtain ⟨f, hf, hfpoly⟩ := exists_localRestriction hYX y
  let : IsRegularLocalRing (localRingAt (evalPoint x)) :=
    (AffineCotangent.regularRealLocusCriterion x).mpr hx
  let : IsDomain (localRingAt (evalPoint x)) :=
    P103.RegularDomain.domain _ ((IsRegularLocalRing.iff_finrank_cotangentSpace _).mp inferInstance)
  have hi : Function.Injective f := by
    apply (injective_iff_map_eq_zero f).mpr
    intro a ha
    by_contra! hn
    have hdrop := ringKrullDim_succ_le_of_surjective f hf
      (mem_nonZeroDivisors_of_ne_zero hn) ha
    change localDimension (evalPoint y) + 1 ≤ localDimension (evalPoint x) at hdrop
    have hlt : (d : WithBot ℕ∞) + 1 ≤ (d : WithBot ℕ∞) :=
      (add_le_add_left hdim 1).trans (hdrop.trans_eq hd)
    have hdlt : d + 1 ≤ d := by exact_mod_cast hlt
    omega
  exact ⟨RingEquiv.ofBijective f ⟨hi, hf⟩, hfpoly⟩

private theorem exists_singleEquation {n : ℕ} {P : Set (Point n)} (hP : isAlgebraic P) :
    ∃ p : Poly n, ∀ z : Point n, z ∈ P ↔ eval z p = 0 := by
  classical
  obtain ⟨s, hs⟩ := IsNoetherian.noetherian (vanishingIdeal P)
  refine ⟨∑ p ∈ s, p ^ 2, fun z => ?_⟩
  rw [map_sum]
  simp only [map_pow, Finset.sum_eq_zero_iff_of_nonneg (fun p _ => sq_nonneg (eval z p)),
    pow_eq_zero_iff (by decide : 2 ≠ 0)]
  constructor
  · intro hz p hp
    exact mem_vanishingIdeal.mp (hs ▸ Ideal.subset_span hp) z hz
  · intro hz
    rw [← zariskiClosure_eq hP]
    intro p hp
    change p ∈ vanishingIdeal P at hp
    have hle : vanishingIdeal P ≤ RingHom.ker (eval z) := by
      rw [← hs]
      exact Ideal.span_le.mpr hz
    exact hle hp

private theorem exists_multiplier {n : ℕ} {X : Set (Point n)} (x : X) {p : Poly n}
    (hp : localPolynomial x p = 0) :
    ∃ q : Poly n, eval x.val q ≠ 0 ∧ q * p ∈ vanishingIdeal X := by
  obtain ⟨a, ha⟩ := (IsLocalization.map_eq_zero_iff (pointIdeal (evalPoint x)).primeCompl
    (localRingAt (evalPoint x)) _).mp hp
  obtain ⟨q, hq⟩ := Ideal.Quotient.mk_surjective a.val
  refine ⟨q, ?_, Ideal.Quotient.eq_zero_iff_mem.mp ?_⟩
  · have h := a.property
    change a.val ∉ pointIdeal (evalPoint x) at h
    rw [← hq] at h
    change evalPoint x (Ideal.Quotient.mk (vanishingIdeal X) q) ≠ 0 at h
    rwa [evalPoint_mk] at h
  · rw [map_mul, hq]
    exact ha

theorem removeComponents : Specs.GEO13_RemoveComponents.RemoveComponents := by
  intro n d X P hX _ hreg hPX hP hclopen
  let Y := X \ P
  have hYopen : IsOpen (Subtype.val ⁻¹' Y : Set X) := by
    have hEq : (Subtype.val ⁻¹' Y : Set X) = (Subtype.val ⁻¹' P)ᶜ := by
      ext x
      simp [Y]
    rw [hEq]
    exact hclopen.1.isOpen_compl
  refine ⟨?_, ?_⟩
  · obtain ⟨p, hp⟩ := exists_singleEquation hP
    have hYP : zariskiClosure Y ⊆ X := zariskiClosure_minimal hX sdiff_subset
    have hEq : zariskiClosure Y = Y := by
      refine Subset.antisymm (fun z hz => ⟨hYP hz, ?_⟩) subset_zariskiClosure
      intro hzP
      let y : P := ⟨z, hzP⟩
      let x : X := ⟨z, hPX hzP⟩
      obtain ⟨f, hf⟩ := exists_localRestrictionEquiv hX hPX hclopen.2 y (hreg x)
      have hpP : p ∈ vanishingIdeal P :=
        mem_vanishingIdeal.mpr fun z hz => (hp z).mp hz
      have hpy : localPolynomial y p = 0 := by
        simp [localPolynomial, Ideal.Quotient.eq_zero_iff_mem.mpr hpP]
      have hpx : localPolynomial x p = 0 := f.injective (by rw [hf, hpy, map_zero])
      obtain ⟨q, hq, hqp⟩ := exists_multiplier x hpx
      have hqY : q ∈ vanishingIdeal Y := by
        apply mem_vanishingIdeal.mpr
        intro w hw
        have hm := mem_vanishingIdeal.mp hqp w hw.1
        rw [map_mul] at hm
        exact (mul_eq_zero.mp hm).resolve_right (fun h => hw.2 ((hp w).mpr h))
      exact hq (hz q hqY)
    change isAlgebraic Y
    rw [← hEq]
    exact isAlgebraic_zariskiClosure
  · intro y
    let x : X := ⟨y.val, y.property.1⟩
    obtain ⟨f, _⟩ := exists_localRestrictionEquiv hX sdiff_subset hYopen y (hreg x)
    exact (localRingChange x y f).2.mp (hreg x)

end

end JointGeometry.RealAffine
