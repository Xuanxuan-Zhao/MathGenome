import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_D03_A02_Exceptional
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D03_A02_Line
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D03_A02_Pairing
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D03_A02_Last
import MathGenome.Internal.AdvancedCommutativeAlgebra.AdvCommAlg.CohenMacaulay.FinitelyGeneratedFieldExtension
import MathGenome.Internal.AdvancedCommutativeAlgebra.AdvCommAlg.CohenMacaulay.SerreDepthConditions
import Mathlib.RingTheory.QuasiFinite.Basic
import Batteries.Tactic.OpenPrivate

namespace JointGeometry.Exceptional

open Residual AdvCommAlg.CohenMacaulay
open AdvCommAlg.CohenMacaulay.FinitelyGeneratedFieldExtension
open RingTheory.Sequence

noncomputable section

universe u
set_option maxHeartbeats 1200000

/-- The pairing transports precomposition with the line retraction to a
projection onto its kernel ideal's annihilator. -/
private theorem annihilator_projective_quotient {R T : Type u} [CommRing R] [CommRing T]
    [Algebra R T] [Module.Projective R T] (f : T →ₐ[R] R)
    (ell : T →ₗ[R] R) (pairing : T ≃ₗ[R] Module.Dual R T)
    (hpair : ∀ x y, pairing x y = ell (x * y)) :
    Module.Projective R (T ⧸ Module.annihilator T (RingHom.ker f.toRingHom)) := by
  let D := RingHom.ker f.toRingHom
  let N := Module.annihilator T D
  let π := (Ideal.Quotient.mkₐ R N).toLinearMap
  let split := (Algebra.linearMap R T).comp f.toLinearMap
  let proj : T →ₗ[R] T :=
    pairing.symm.toLinearMap.comp (((LinearMap.lcomp R R) split).comp pairing.toLinearMap)
  have hproj (x y : T) : pairing (proj x) y = pairing x (split y) := by
    change pairing (pairing.symm (pairing x ∘ₗ split)) y = _
    rw [LinearEquiv.apply_symm_apply, LinearMap.comp_apply]
  have hmem (x : T) : proj x ∈ N := by
    apply Module.mem_annihilator.mpr
    intro z
    apply Subtype.ext
    change proj x * (z : T) = 0
    apply pairing.injective
    apply LinearMap.ext
    intro y
    rw [map_zero, LinearMap.zero_apply, hpair, mul_assoc, ← hpair, hproj]
    have hz : f (z : T) = 0 := z.property
    simp [split, hz]
  have hfix (x : T) (hx : x ∈ N) : proj x = x := by
    apply pairing.injective
    apply LinearMap.ext
    intro y
    rw [hproj]
    have hz : y - split y ∈ D := by
      change f (y - split y) = 0
      simp [split]
    have h := congrArg Subtype.val (Module.mem_annihilator.mp hx ⟨y - split y, hz⟩)
    change x * (y - split y) = 0 at h
    rw [mul_sub, sub_eq_zero] at h
    rw [hpair, hpair, h]
  let incl : (T ⧸ N) →ₗ[R] T :=
    (N.restrictScalars R).liftQ (LinearMap.id - proj) (by
      intro x hx
      change x - proj x = 0
      rw [hfix x hx, sub_self])
  apply Module.Projective.of_split incl π
  apply LinearMap.ext
  intro z
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
  change π (x - proj x) = Ideal.Quotient.mk N x
  rw [map_sub, show π (proj x) = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr (hmem x),
    sub_zero]
  rfl

private theorem lineResidualCM {K : Type u} [Field K] [Infinite K] {n d : ℕ}
    (hn : 2 ≤ n) (hd : 3 ≤ d) (g : List (S K n)) (hlen : g.length = n - 1)
    (hh : ∀ f ∈ g, f.IsHomogeneous d) (hr : IsRegular (S K n) g)
    (H : Ideal (S K n)) (hH : H = Ideal.ofList g)
    (D : Ideal (S K n ⧸ H)) (p : Ideal (S K n))
    (hp : p = D.comap (Ideal.Quotient.mk H))
    (he : Specs.JointGeometry.Line.HasLineCoordinates p) :
    CohenMacaulayRing ((S K n ⧸ H) ⧸ Module.annihilator (S K n ⧸ H) D) := by
  subst H
  let R := MvPolynomial (Fin 2) K
  let H := Ideal.ofList g
  let T := S K n ⧸ H
  let q := Ideal.Quotient.mk H
  obtain ⟨e, he⟩ := he
  let line : S K n →ₐ[K] R := e.symm.toAlgHom.comp (Ideal.Quotient.mkₐ K p)
  have hline (x : S K n) : line x = 0 ↔ x ∈ p := by
    change e.symm (Ideal.Quotient.mk p x) = 0 ↔ _
    rw [← map_zero e.symm, e.symm.injective.eq_iff, Ideal.Quotient.eq_zero_iff_mem]
  have hHp : H ≤ p := by
    rw [hp]
    exact Ideal.mk_ker.symm.trans_le (Ideal.ker_le_comap q)
  have hhom (x : S K n) (m : ℕ) (hx : x.IsHomogeneous m) :
      (line x).IsHomogeneous m := by
    have hm : (Ideal.Quotient.mkₐ K p) x ∈
        (MvPolynomial.homogeneousSubmodule (Fin 2) K m).map e.toLinearMap := by
      rw [he m]
      exact Submodule.mem_map_of_mem hx
    obtain ⟨y, hy, hxy⟩ := hm
    change e y = (Ideal.Quotient.mkₐ K p) x at hxy
    change (e.symm ((Ideal.Quotient.mkₐ K p) x)).IsHomogeneous m
    rw [← hxy, e.symm_apply_apply]
    exact hy
  obtain ⟨w, _, ⟨e', hw⟩, _, _, r, b, _, s, ell, pairing, hpair, _⟩ :=
    GEO02_D03_A02_Pairing.perfectMultiplicationPairing K n d hn hd g hlen hh hr line
      (e.symm.surjective.comp Ideal.Quotient.mk_surjective) hhom
      (fun x hx => (hline x).mpr (hHp hx))
  let param : R →ₐ[K] T := MvPolynomial.aeval (fun i => q (w i))
  let : Algebra R T := param.toRingHom.toAlgebra
  -- The change of coordinates on the line makes the parameter map a section.
  let fK : T →ₐ[K] R := e'.symm.toAlgHom.comp
    (e.symm.toAlgHom.comp (Ideal.Quotient.factorₐ K hHp))
  have hfK : fK.comp param = AlgHom.id K R := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply, param, MvPolynomial.aeval_X]
    change e'.symm (line (w i)) = MvPolynomial.X i
    rw [← hw, e'.symm_apply_apply]
  let f : T →ₐ[R] R :=
    { fK.toRingHom with
      commutes' := fun c => DFunLike.congr_fun hfK c }
  have hf : RingHom.ker f.toRingHom = D := by
    ext z
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
    change e'.symm (line x) = 0 ↔ q x ∈ D
    rw [← map_zero e'.symm, e'.symm.injective.eq_iff, hline, hp]
    rfl
  let : Module.Projective R T := Module.Projective.of_basis b
  have : Module.Projective R (T ⧸ Module.annihilator T D) := by
    rw [← hf]
    exact annihilator_projective_quotient f ell pairing hpair
  let : Module.Finite R T := Module.Finite.of_basis b
  let N := Module.annihilator T D
  let : Module.Finite R (T ⧸ N) :=
    Module.Finite.of_surjective (Ideal.Quotient.mkₐ R N).toLinearMap Ideal.Quotient.mk_surjective
  exact cohenMacaulayRing_of_flat_artinianFibers R (T ⧸ N) (fun _ => inferInstance)
    (polynomialCohenMacaulay K 2)


variable {K : Type u} [Field K] {n d : ℕ} {V : Submodule K (S K n)}
  {G : List (S K n)}

open private cut_le_residual from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D03_A02_Induction

private theorem cutCM (ha : Admissible d V G) (i : Fin G.length)
    (hres : I G (i.val + 1) ≠ ⊤) (hCM : CohenMacaulayRing (A G i.val)) :
    CohenMacaulayRing (B G i) := by
  let L := I G i.val
  let H := Ideal.span ({G.get i} : Set (S K n))
  let z := Ideal.Quotient.mk L (G.get i)
  have hm : H.map (Ideal.Quotient.mk L) = Ideal.ofList [z] := by
    rw [Ideal.ofList_singleton, Ideal.map_span, Set.image_singleton]
  let e := (Ideal.quotEquivOfEq hm.symm).trans (DoubleQuot.quotQuotEquivQuotSup L H)
  have hproper : Ideal.ofList [z] ≠ ⊤ := by
    intro ht
    have : Subsingleton ((S K n ⧸ L) ⧸ Ideal.ofList [z]) :=
      Ideal.Quotient.subsingleton_iff.mpr ht
    have : Subsingleton (B G i) := e.surjective.subsingleton
    exact hres (top_le_iff.mp ((Ideal.Quotient.subsingleton_iff.mp ‹Subsingleton (B G i)›).ge.trans
      (cut_le_residual G i)))
  have hr : IsRegular (A G i.val) [z] := by
    refine ⟨(isWeaklyRegular_singleton_iff _ _).mpr (ha.2 i).2.2, ?_⟩
    rw [smul_eq_mul, Ideal.mul_top]
    exact hproper.symm
  exact (cohenMacaulayRing_iff_of_ringEquiv e).mp (regularQuotientCohenMacaulay hCM _ hr)

private theorem isolated_of_cutCM (i : Fin G.length)
    {s : Finset (Ideal (B G i))} (hs : IsDecomposition (cutIdeal G i) s)
    (hCM : CohenMacaulayRing (B G i)) :
    ∀ D ∈ s, IsIsolated s D := by
  have hserre := ((cohenMacaulay_iff_forall_serreCondition (R := B G i) (M := B G i)).mp
    ((FinitelyGeneratedFieldExtension.cohenMacaulayRing_iff_self (B G i)).mp hCM)) 1
  have hmin := (serreCondition_one_iff_associatedPrimes_eq_minimalPrimes (R := B G i) (M := B G i)).mp hserre
  rw [Module.annihilator_eq_bot.mpr (by infer_instance : FaithfulSMul (B G i) (B G i))] at hmin
  intro D hD D' hD' hle
  have hmem (E : Ideal (B G i)) (hE : E ∈ s) : E.radical ∈ minimalPrimes (B G i) := by
    change E.radical ∈ (⊥ : Ideal (B G i)).minimalPrimes
    rw [← hmin, Primary.associatedPrimes_of_decomposition hs]
    exact ⟨E, hE, rfl⟩
  exact (hmem D hD).2 (hmem D' hD').1 hle

private theorem degree_before_line (hd : 0 < d) (ha : Admissible d V G)
    (j : Fin G.length) (s : ∀ i : Fin G.length, Finset (Ideal (B G i)))
    (hj : j.val + 2 = n) (hs : Specs.JointGeometry.Line.ExceptionalPattern G j s) :
    ∀ r ≤ j.val, degree (Ideal.Quotient.mkₐ K (I G r)) = d ^ r := by
  intro r
  induction r with
  | zero =>
    intro _
    simpa using Accounting.initialDegree G
  | succ r ih =>
    intro h
    let q : Fin G.length := ⟨r, by have := j.isLt; omega⟩
    have hq : q.val < j.val := by dsimp [q]; omega
    have hdeg := Accounting.residualDegree hd ha q (by omega) (s q) (hs.1 q hq.le)
    rw [hs.2.1 q hq, add_zero] at hdeg
    change degree (Ideal.Quotient.mkₐ K (I G (r + 1))) =
      d * degree (Ideal.Quotient.mkₐ K (I G r)) at hdeg
    rw [hdeg, ih (by omega), pow_succ']

theorem exceptionalPower : Specs.JointGeometry.Exceptional.exceptionalPowerType.{u} := by
  intro K _ _ n d V G hn hd ha hz hlen hnz j i s hj hi hs hdec
  have hdpos : 0 < d := by omega
  have hji : j.val + 1 = i.val := by omega
  have hjn : j.val < n := by omega
  have hin : i.val < n := by omega
  obtain ⟨hbefore, hcut, hreg, _⟩ := Line.exceptionalCompleteIntersection hn hd ha j s hj hs
  obtain ⟨D, _, _, _, ht, _, _, ⟨p, hp, _, _, he⟩, hann, _⟩ :=
    Line.exceptionalLine hn hd ha j s hj hs
  have hg : ∀ f ∈ G.take (n - 1), f.IsHomogeneous d := by
    intro f hf
    obtain ⟨q, hq⟩ := List.mem_iff_get.mp (List.mem_of_mem_take hf)
    exact ha.1 (hq ▸ (ha.2 q).1)
  have hlength : (G.take (n - 1)).length = n - 1 := by
    rw [List.length_take, hlen, Nat.min_eq_left (by omega)]
  have hCM := lineResidualCM hn hd (G.take (n - 1)) hlength hg hreg
    (cutIdeal G j) hcut D p.asIdeal hp he
  have hprevCM : CohenMacaulayRing (A G i.val) := by
    rw [← hji]
    rw [← hann] at hCM
    exact (cohenMacaulayRing_iff_of_ringEquiv
      (Purity.cutResidualAlgEquiv G j (s j) (hs.1 j le_rfl)).toRingEquiv).mp hCM
  have hcutCM := cutCM ha i (by simpa only [hi] using hnz) hprevCM
  have hiso := isolated_of_cutCM i hdec hcutCM
  have hkill := Discard.residualIdealAnnihilatedWithoutEmbedded ha i hin (s i) hdec hiso
  have hold : ∀ x ∈ I G i.val, t K n ^ 1 * x ∈ J G i.val := by
    rw [← hji]
    apply Induction.saturationStep G j (s j) (hs.1 j le_rfl) 0 1
    · intro x hx
      simpa only [hbefore j.val le_rfl, pow_zero, one_mul] using hx
    · dsimp only
      intro x hx
      rw [hann] at hx
      have h := congrArg Subtype.val (Module.mem_annihilator.mp hx ⟨_, ht⟩)
      change x * Ideal.Quotient.mk (cutIdeal G j) (t K n) = 0 at h
      simpa only [pow_one, mul_comm] using h
  -- The discarded line costs one power, and the final cut costs only its
  -- isolated multiplicity because it is Cohen–Macaulay.
  let kn := k (cutIdeal G i) (s i)
  have hfinal : ∀ x ∈ I G n, t K n ^ (1 + kn) * x ∈ J G n := by
    have hstep := Induction.saturationStep G i (s i) hdec 1 kn hold hkill
    simpa only [hi] using hstep
  let δ (q : ℕ) := degree (Ideal.Quotient.mkₐ K (I G q))
  have hpdeg : δ j.val = d ^ j.val := degree_before_line hdpos ha j s hj hs j.val le_rfl
  have hjdeg : δ (j.val + 1) + k (cutIdeal G j) (s j) = d * δ j.val :=
    Accounting.residualDegree hdpos ha j hjn (s j) (hs.1 j le_rfl)
  have hkone : k (cutIdeal G j) (s j) = 1 := hs.2.2
  rw [hkone, hji, hpdeg, ← pow_succ', hji] at hjdeg
  have hideg : δ (i.val + 1) + kn = d * δ i.val :=
    Accounting.residualDegree hdpos ha i hin (s i) hdec
  rw [hi] at hideg
  let m := δ n
  have htotal : m + kn + d = d ^ n := by
    change δ n + kn + d = _
    rw [hideg, ← Nat.mul_succ, Nat.succ_eq_add_one, hjdeg, ← pow_succ', hi]
  obtain ⟨hm, f, hf, _, hmem⟩ := GEO02.Last.lastHypersurface ha hz hlen hnz
  change 0 < m at hm
  change t K n ^ (m + d - 1) ∈ I G n ⊔ Ideal.span {f} at hmem
  have hpower : 1 + kn + (m + d - 1) = d ^ n := by omega
  have hJ : J G n ≤ Ideal.span (V : Set (S K n)) := by
    apply Ideal.span_le.mpr
    intro x hx
    obtain ⟨q, hq⟩ := List.mem_iff_get.mp (List.mem_of_mem_take hx)
    exact Ideal.subset_span (hq ▸ (ha.2 q).1)
  rw [sup_comm, Ideal.mem_span_singleton_sup] at hmem
  obtain ⟨z, x, hx, heq⟩ := hmem
  rw [← hpower, pow_add, ← heq, mul_add, ← mul_assoc]
  exact Ideal.add_mem _
    (Ideal.mul_mem_left _ _ (Ideal.subset_span hf))
    (hJ (hfinal x hx))

end
end JointGeometry.Exceptional
