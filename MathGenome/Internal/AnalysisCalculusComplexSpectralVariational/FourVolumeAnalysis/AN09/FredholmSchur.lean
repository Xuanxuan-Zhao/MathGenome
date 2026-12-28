import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.FredholmSchur
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.FredholmShift
import Mathlib.Analysis.LocallyConvex.HahnBanach

noncomputable section
namespace FourVolumeAnalysis.AN09.FredholmSchur
open ContinuousLinearMap
open scoped Topology
variable {X M N : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  [NormedAddCommGroup M] [NormedSpace ℂ M] [NormedAddCommGroup N] [NormedSpace ℂ N]

theorem shears : Spec.shears := by
  intro M N _ _ _ _ U V
  constructor <;> ext x <;> simp [upper, lower]

/-- Changing the signs gives the inverse shears, still holomorphic even
when holomorphy is given only for the original operator families. -/
theorem inverseShears {s : Set ℂ} (U : ℂ → N →L[ℂ] M) (V : ℂ → M →L[ℂ] N)
    (hu : DifferentiableOn ℂ (fun z => upper (U z)) s)
    (hv : DifferentiableOn ℂ (fun z => lower (V z)) s) :
    DifferentiableOn ℂ (fun z => upper (-U z)) s ∧
    DifferentiableOn ℂ (fun z => lower (-V z)) s ∧
    ∀ z, upper (-U z) * upper (U z) = 1 ∧ lower (-V z) * lower (V z) = 1 := by
  let I : (M × N) →L[ℂ] (M × N) := 1
  refine ⟨?_,?_,fun z => by simpa using shears (-U z) (-V z)⟩
  · apply ((differentiableOn_const (I + I)).sub hu).congr
    intro z _
    ext x <;> simp [upper, I]
  · apply ((differentiableOn_const (I + I)).sub hv).congr
    intro z _
    ext x <;> simp [lower, I]


private theorem analyticDet [FiniteDimensional ℂ N] {s : Set ℂ} (hs : IsOpen s)
    (L : ℂ → N →L[ℂ] N) (hl : DifferentiableOn ℂ L s) :
    AnalyticOnNhd ℂ (fun z => LinearMap.det (L z).toLinearMap) s := by
  let b := Module.finBasis ℂ N
  apply DifferentiableOn.analyticOnNhd _ hs
  simp only [← LinearMap.det_toMatrix b, Matrix.det_apply', LinearMap.toMatrix_apply]
  apply DifferentiableOn.fun_sum
  intro σ _
  apply DifferentiableOn.const_mul
  apply DifferentiableOn.fun_finsetProd
  intro i _
  exact (b.coord (σ i)).toContinuousLinearMap.differentiable.comp_differentiableOn
    (hl.clm_apply (differentiableOn_const (c := b i)))

omit [CompleteSpace X] in
private theorem criterion (T : X →L[ℂ] X) (ht : IsUnit T ↔ Function.Injective T)
    (p q : (M × N) ≃L[ℂ] X) [FiniteDimensional ℂ N]
    (A J : M →L[ℂ] M) (B : N →L[ℂ] M) (C : M →L[ℂ] N) (D : N →L[ℂ] N)
    (aj : A * J = 1) (ja : J * A = 1)
    (h : ∀ m n, q.symm (T (p (m,n))) = (A m + B n, C m + D n)) :
    IsUnit T ↔ LinearMap.det (D - (C.comp J).comp B).toLinearMap ≠ 0 := by
  rw [ht, ne_eq, LinearMap.det_eq_zero_iff_ker_ne_bot, not_ne_iff, LinearMap.ker_eq_bot']
  constructor
  · intro hi n hn
    change D n - C (J (B n)) = 0 at hn
    have he : p (-J (B n),n) = p (0,0) := by
      apply hi
      apply q.symm.injective
      have hj : A (J (B n)) = B n := DFunLike.congr_fun aj (B n)
      simp [h, hj, sub_eq_zero.mp hn]
    exact congrArg Prod.snd (p.injective he)
  · intro hi
    change Function.Injective T.toLinearMap
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    obtain ⟨⟨m,n⟩,rfl⟩ := p.surjective x
    change T (p (m,n)) = 0 at hx
    have he := h m n
    rw [hx, map_zero, eq_comm, Prod.mk_eq_zero] at he
    have hm : m = -J (B n) := by
      have hj : J (A m) = m := DFunLike.congr_fun ja m
      rw [← hj, eq_neg_of_add_eq_zero_left he.1, map_neg]
    have hn : n = 0 := by
      apply hi
      change D n - C (J (B n)) = 0
      simpa [hm, sub_eq_neg_add] using he.2
    simp [hm, hn]

omit [CompleteSpace X] in
private theorem reduceBlocks [CompleteSpace M] [FiniteDimensional ℂ N]
    (F : ℂ → X →L[ℂ] X) (s : Set ℂ) (hs : IsOpen s)
    (ht : ∀ z ∈ s, IsUnit (F z) ↔ Function.Injective (F z))
    (p q : (M × N) ≃L[ℂ] X)
    (A : ℂ → M →L[ℂ] M) (B : ℂ → N →L[ℂ] M) (C : ℂ → M →L[ℂ] N)
    (D : ℂ → N →L[ℂ] N)
    (ha : DifferentiableOn ℂ A s) (hb : DifferentiableOn ℂ B s)
    (hc : DifferentiableOn ℂ C s) (hd : DifferentiableOn ℂ D s)
    (hu : ∀ z ∈ s, IsUnit (A z))
    (h : ∀ z m n, q.symm (F z (p (m,n))) = (A z m + B z n, C z m + D z n)) :
    Reduced F s p q := by
  let J := fun z => Ring.inverse (A z)
  have hj : DifferentiableOn ℂ J s := by
    intro z hz
    exact (analyticAt_inverse (𝕜 := ℂ) (hu z hz).unit).differentiableAt.comp_differentiableWithinAt
      z (ha z hz)
  let L := fun z => D z - ((C z).comp (J z)).comp (B z)
  have hl : DifferentiableOn ℂ L s := hd.sub ((hc.clm_comp hj).clm_comp hb)
  refine ⟨A,J,B,C,D,L,ha,hj,hb,hc,hd,hl,?_,?_,analyticDet hs L hl,?_⟩
  · exact (differentiableOn_const _).add ((differentiableOn_const (inl ℂ M N)).clm_comp
      ((hj.clm_comp hb).clm_comp (differentiableOn_const (snd ℂ M N))))
  · exact (differentiableOn_const _).add ((differentiableOn_const (inr ℂ M N)).clm_comp
      ((hc.clm_comp hj).clm_comp (differentiableOn_const (fst ℂ M N))))
  intro z hz
  have aj : A z * J z = 1 := Ring.mul_inverse_cancel _ (hu z hz)
  have ja : J z * A z = 1 := Ring.inverse_mul_cancel _ (hu z hz)
  refine ⟨aj,ja,rfl,h z,?_,criterion _ (ht z hz) p q _ _ _ _ _ aj ja (h z),?_⟩
  · rintro ⟨m,n⟩
    have h₁ : A z (J z (B z n)) = B z n := DFunLike.congr_fun aj _
    have h₂ : J z (A z m) = m := DFunLike.congr_fun ja _
    change lower _ _ = q.symm (F z (p (m + -(J z (B z n)), n + 0)))
    rw [h]
    simp [lower, L, h₁, h₂, sub_eq_add_neg, add_assoc, add_comm, add_left_comm]
  · intro h0
    have : Subsingleton N := (Module.finrank_zero_iff (R := ℂ)).mp h0
    exact LinearMap.det_eq_one_of_subsingleton _

omit [CompleteSpace X] in
private theorem near [CompleteSpace M] [FiniteDimensional ℂ N]
    (F : ℂ → X →L[ℂ] X) (Ω : Set ℂ) (ho : IsOpen Ω) (hf : DifferentiableOn ℂ F Ω)
    (ht : ∀ z ∈ Ω, IsUnit (F z) ↔ Function.Injective (F z))
    (a : ℂ) (ha : a ∈ Ω) (p q : (M × N) ≃L[ℂ] X)
    (h0 : ∀ m, q (m,0) = F a (p (m,0))) :
    ∃ r : ℝ, 0 < r ∧ Metric.ball a r ⊆ Ω ∧ Reduced F (Metric.ball a r) p q := by
  let G := fun z => q.symm.toContinuousLinearMap.comp ((F z).comp p.toContinuousLinearMap)
  have hg : DifferentiableOn ℂ G Ω :=
    (differentiableOn_const _).clm_comp (hf.clm_comp (differentiableOn_const _))
  let A := fun z => (fst ℂ M N).comp ((G z).comp (inl ℂ M N))
  let B := fun z => (fst ℂ M N).comp ((G z).comp (inr ℂ M N))
  let C := fun z => (snd ℂ M N).comp ((G z).comp (inl ℂ M N))
  let D := fun z => (snd ℂ M N).comp ((G z).comp (inr ℂ M N))
  have hA : DifferentiableOn ℂ A Ω :=
    (differentiableOn_const _).clm_comp (hg.clm_comp (differentiableOn_const _))
  have he : A a = 1 := by
    ext m
    change (q.symm (F a (p (m,0)))).1 = m
    rw [← h0, q.symm_apply_apply]
  have hn : ∀ᶠ z in 𝓝 a, IsUnit (A z) :=
    (hA.continuousOn.continuousAt (ho.mem_nhds ha)).eventually
      (Units.isOpen.eventually_mem (show IsUnit (A a) by rw [he]; exact isUnit_one))
  obtain ⟨r, hr, hs⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem (ho.mem_nhds ha) hn)
  have hi : Metric.ball a r ⊆ Ω := fun _ hz => (hs hz).1
  refine ⟨r,hr,hi,reduceBlocks F _ Metric.isOpen_ball (fun z hz => ht z (hi hz))
    p q A B C D (hA.mono hi) ?_ ?_ ?_ (fun _ hz => (hs hz).2) ?_⟩
  · exact (differentiableOn_const _).clm_comp ((hg.mono hi).clm_comp (differentiableOn_const _))
  · exact (differentiableOn_const _).clm_comp ((hg.mono hi).clm_comp (differentiableOn_const _))
  · exact (differentiableOn_const _).clm_comp ((hg.mono hi).clm_comp (differentiableOn_const _))
  · intro z m n
    change G z (m,n) = G z (m,0) + G z (0,n)
    rw [← map_add]
    simp

private theorem rangeEquiv (T : X →L[ℂ] X) (hr : IsClosed (T.range : Set X))
    (P : Submodule ℂ X) (hp : Submodule.IsTopCompl P T.ker) :
    ∃ g : P ≃L[ℂ] T.range, ∀ x : P, (g x : X) = T x := by
  have : CompleteSpace P := hp.isClosed.completeSpace_coe
  have : CompleteSpace T.range := hr.completeSpace_coe
  let f := T.rangeRestrict.comp P.subtypeL
  have hi : f.ker = ⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    exact Subtype.ext (Submodule.disjoint_def.mp hp.isCompl.disjoint x x.property
      (show T x = 0 from congrArg Subtype.val hx))
  have hs : f.range = ⊤ := by
    apply LinearMap.range_eq_top.mpr
    rintro ⟨y,x,rfl⟩
    obtain ⟨⟨m,n⟩,he⟩ := (P.prodEquivOfIsTopCompl T.ker hp).surjective x
    refine ⟨m, Subtype.ext ?_⟩
    change T m = T x
    rw [← he, Submodule.prodEquivOfIsTopCompl_apply, map_add, show T n = 0 from n.property,
      add_zero]
  exact ⟨ContinuousLinearEquiv.ofBijective f hi hs, fun _ => rfl⟩

theorem localReduction : Spec.localReduction := by
  intro X _ _ _ Ω ho K hk hc a ha F N R
  have hindex := FredholmShift.indexZero (K a) (hc a ha) 1 one_ne_zero
  rw [one_smul] at hindex
  obtain ⟨h,hz⟩ := hindex
  have hr : IsClosed (R : Set X) := h.1
  have hn : FiniteDimensional ℂ N := h.2.1
  have hcok : FiniteDimensional ℂ (X ⧸ R) := h.2.2
  change (Module.finrank ℂ N : ℤ) - (Module.finrank ℂ (X ⧸ R) : ℤ) = 0 at hz
  have hd := Int.ofNat_inj.mp (sub_eq_zero.mp hz)
  obtain ⟨M,hm⟩ := (Submodule.ClosedComplemented.of_finiteDimensional N).exists_isTopCompl
  obtain ⟨Q,hq⟩ :=
    (Submodule.ClosedComplemented.of_finiteDimensional_quotient hr).exists_isTopCompl
  obtain ⟨g,hg⟩ := rangeEquiv (F a) hr M hm.symm
  let t := R.quotientEquivOfIsCompl Q hq.isCompl
  have : FiniteDimensional ℂ Q := Module.Finite.equiv t
  have : Fact (IsClosed (R : Set X)) := ⟨hr⟩
  let e : N ≃L[ℂ] (X ⧸ R) := ContinuousLinearEquiv.ofFinrankEq hd
  let w := e.trans t.toContinuousLinearEquiv
  let q := (g.prodCongr w).trans (R.prodEquivOfIsTopCompl Q hq)
  have hq0 : ∀ m : M, q (m,0) = F a m := by
    intro m
    change (g m : X) + (w 0 : X) = F a m
    rw [map_zero, Submodule.coe_zero, add_zero, hg]
  refine ⟨hn,hr,M,hm.symm,q,e,hq0,?_,?_⟩
  · intro n
    change R.mkQ ((g 0 : X) + (w n : X)) = e n
    rw [map_zero, Submodule.coe_zero, zero_add]
    apply t.injective
    exact Submodule.quotientEquivOfIsCompl_apply_mk_right hq.isCompl (w n)
  · have : CompleteSpace M := hm.symm.isClosed.completeSpace_coe
    refine near F Ω ho ((differentiableOn_const _).sub hk) ?_ a ha _ q ?_
    · intro z hz
      have H := FredholmShift.invertibility (K z) (hc z hz) 1 one_ne_zero
      simp only [one_smul] at H
      exact H.2.1
    · intro m
      rw [hq0, Submodule.prodEquivOfIsTopCompl_apply, Submodule.coe_zero, add_zero]

end FourVolumeAnalysis.AN09.FredholmSchur
