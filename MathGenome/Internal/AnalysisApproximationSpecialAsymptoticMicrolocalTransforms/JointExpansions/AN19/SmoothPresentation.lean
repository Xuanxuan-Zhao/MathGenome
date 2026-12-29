import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors
import Mathlib.RingTheory.AdicCompletion.Noetherian
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.SmoothPresentation
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.FormalParameters
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
import Mathlib.Algebra.Module.SpanRankOperations
import MathGenome.Internal.AlgebraCore.P103.Ch06.KrullHeight

noncomputable section
open FourVolumes.AN05 MvPolynomial IsLocalRing
namespace JointExpansions.AN19
open Parameters ParameterSpec
namespace Presentation
variable {n m k : ℕ} (p : affinePoint n) (e : Fin n ≃ Fin m ⊕ Fin k)

/-- Choose a basis among the given generators modulo the square of the maximal ideal. -/
lemma select {R : Type} [CommRing R] [IsRegularLocalRing R] (x : Fin n → R)
    (hx : Ideal.span (Set.range x) = maximalIdeal R) :
    ∃ s : Set (Fin n), Ideal.span (x '' s) = maximalIdeal R ∧
      (s.ncard : WithBot ℕ∞) = ringKrullDim R := by
  classical
  let M := maximalIdeal R
  let y : Fin n → M := fun i => ⟨x i, by unfold M; rw [← hx]; exact Ideal.subset_span (Set.mem_range_self i)⟩
  let z := M.toCotangent ∘ y
  have E (s : Set (Fin n)) : Submodule.span (ResidueField R) (z '' s) = ⊤ ↔
      Ideal.span (x '' s) = M := by
    rw [show z '' s = M.toCotangent '' (y '' s) from Set.image_comp ..,
      CotangentSpace.span_image_eq_top_iff,
      ← (Submodule.map_injective_of_injective M.subtype_injective).eq_iff,
      Submodule.map_span, Submodule.map_top, Submodule.range_subtype, ← Set.image_comp]
    rfl
  obtain ⟨b,hb,hs,hi⟩ := exists_linearIndependent (ResidueField R) (Set.range z)
  choose f hf using show ∀ a : b, ∃ i, z i = a.val from fun a => hb a.property
  have hf' : Function.Injective f := fun a d h => Subtype.ext
    ((hf a).symm.trans ((congrArg z h).trans (hf d)))
  have hB : Submodule.span (ResidueField R) b = ⊤ := by
    rw [hs, ← Set.image_univ, E, Set.image_univ]
    exact hx
  refine ⟨Set.range f, (E _).mp ?_, ?_⟩
  · rw [← Set.range_comp, show z ∘ f = Subtype.val from funext hf, Subtype.range_coe]
    exact hB
  · let := Fintype.ofInjective f hf'
    let B := Module.Basis.mk hi (by rw [Subtype.range_coe,hB])
    rw [Set.ncard_range_of_injective hf', Nat.card_eq_fintype_card,
      ← Module.finrank_eq_card_basis B, ← spanFinrank_maximalIdeal_eq_finrank_cotangentSpace,
      IsRegularLocalRing.spanFinrank_maximalIdeal]

def delta (i : Fin n) : affinePolynomials n := X i - C (p.1 i)
def left := Ideal.span (Set.range (fun j => delta p (e.symm (.inl j))))

lemma chooseBlock (h : smoothAt p) :
    ∃ (m k : ℕ) (e : Fin n ≃ Fin m ⊕ Fin k),
      (m : WithBot ℕ∞) = ringKrullDim (algebraicLocal p) ∧
      Ideal.map (polyMap p) (left p e) = algIdeal p := by
  classical
  have : IsRegularLocalRing (algebraicLocal p) := h
  have : IsLocalRing (algebraicLocal p) := @IsRegularLocalRing.toIsLocalRing _ _ h
  have hM : algIdeal p = maximalIdeal (algebraicLocal p) := map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective
  rw [hM]
  let x := polyMap p ∘ delta p
  have H : Ideal.span (Set.range x) = maximalIdeal (algebraicLocal p) := by
    rw [show Set.range x = polyMap p '' Set.range (delta p) from Set.range_comp ..,
      ← Ideal.map_span, show Ideal.span (Set.range (delta p)) = _ from (ker_point p).symm,
      polyMap, ← Ideal.map_map, ambient_max p, map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective]
  obtain ⟨s,hs,hd⟩ := select x H
  let a := (Fintype.equivFin s).symm
  let b := (Fintype.equivFin {i // i ∉ s}).symm
  let E := (Equiv.sumCongr a b).trans (Equiv.sumCompl (· ∈ s))
  refine ⟨_,_,E.symm,by rw [Set.fintypeCard_eq_ncard]; exact hd,?_⟩
  rw [left, Ideal.map_span, ← Set.range_comp]
  change Ideal.span (Set.range ((x ∘ (Subtype.val : s → Fin n)) ∘ a)) = _
  rw [a.surjective.range_comp, Set.range_comp, Subtype.range_coe]
  exact hs

/-- Clearing a localized relation produces a polynomial whose multiplier is a unit at the point. -/
lemma clearDenom (H : Ideal.map (polyMap p) (left p e) = algIdeal p) (i : Fin n) :
    ∃ d : affinePolynomials n, eval p.1 d ≠ 0 ∧
      ∃ b ∈ left p e, delta p i * d - b ∈ p.2.val := by
  let A := algebraMap (affinePolynomials n) (ambientLocal p.1)
  let q := Ideal.Quotient.mk (localEquations p)
  let S := (RingHom.ker (pointValue p.1)).primeCompl
  have hi : A (delta p i) ∈ maximalIdeal (ambientLocal p.1) := by
    rw [← ambient_max p]
    exact Ideal.mem_map_of_mem _ (by rw [RingHom.mem_ker, pointValue_eq_eval]; simp [delta])
  have hq : A (delta p i) ∈ (left p e ⊔ p.2.val).map A := by
    have h : q (A (delta p i)) ∈ Ideal.map q ((left p e).map A) := by
      rw [Ideal.map_map]
      change polyMap p _ ∈ Ideal.map (polyMap p) _
      rw [H]
      exact Ideal.mem_map_of_mem _ hi
    rw [← Ideal.mem_comap, Ideal.comap_map_of_surjective' q Ideal.Quotient.mk_surjective,
      Ideal.mk_ker] at h
    rw [Ideal.map_sup]
    exact h
  obtain ⟨⟨u,d⟩,hd⟩ := (IsLocalization.mem_map_algebraMap_iff S _).mp hq
  have inj : Function.Injective A := IsLocalization.injective _ (show S ≤ nonZeroDivisors _ from
    fun a ha => mem_nonZeroDivisors_of_ne_zero (fun h => ha (h.symm ▸ Ideal.zero_mem _)))
  have hu : delta p i * d.val ∈ left p e ⊔ p.2.val := by
    rw [show delta p i * d.val = u.val from inj ((map_mul A _ _).trans hd)]
    exact u.property
  obtain ⟨b,hb,c,hc,eq⟩ := Submodule.mem_sup.mp hu
  refine ⟨d.val, ?_, b,hb, ?_⟩
  · rw [← pointValue_eq_eval]
    exact d.property
  · rw [← eq,add_sub_cancel_left]
    exact hc

def slice (w : Cn k) := eval (fun i => p.1 i + Sum.elim (0 : Cn m) w (e i))

lemma slice_left (b : affinePolynomials n) (hb : b ∈ left p e) (w : Cn k) :
    slice p e w b = 0 := by
  suffices left p e ≤ RingHom.ker (slice p e w) from this hb
  rw [left,Ideal.span_le]
  rintro _ ⟨j,rfl⟩
  simp [slice,delta]

/-- On the slice where the parameters vanish, the Jacobian is diagonal with unit entries. -/
lemma equations (H : Ideal.map (polyMap p) (left p e) = algIdeal p) :
    ∃ g : Fin k → affinePolynomials n, (∀ j, g j ∈ p.2.val) ∧
      system p e g 0 = 0 ∧ Function.Bijective (fderiv ℂ (fun w => system p e g (0,w)) 0) := by
  choose d hd b hb hg using fun j : Fin k => clearDenom p e H (e.symm (.inr j))
  let g := fun j => delta p (e.symm (.inr j)) * d j - b j
  let F := fun w => system p e g (0,w)
  have eq (w : Cn k) (j : Fin k) : F w j = w j * slice p e w (d j) := by
    change slice p e w (delta p _ * d j - b j) = _
    rw [map_sub,map_mul,slice_left p e _ (hb j),sub_zero]
    simp [slice,delta]
  refine ⟨g,hg,funext (fun j => (eq 0 j).trans (zero_mul _)),?_⟩
  have D : Differentiable ℂ F :=
    (system_diff p e g).comp (differentiable_const _ |>.prodMk differentiable_id)
  suffices h : Function.Injective (fderiv ℂ F 0) from
    ⟨h,(LinearMap.injective_iff_surjective (f := (fderiv ℂ F 0).toLinearMap)).mp h⟩
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  have T : HasDerivAt (fun t : ℂ => t • v) v 0 := by
    simpa using (hasDerivAt_id' (0 : ℂ)).smul_const v
  have hF : HasDerivAt (fun t : ℂ => F (t • v)) 0 0 := by
    simpa [hv] using! (D ((0 : ℂ) • v)).hasFDerivAt.comp_hasDerivAt 0 T
  funext j
  have Dd : Differentiable ℂ (fun w => system p e d (0,w)) :=
    (system_diff p e d).comp (differentiable_const _ |>.prodMk differentiable_id)
  have dj : Differentiable ℂ (fun t : ℂ => slice p e (t • v) (d j)) :=
    (differentiable_pi.mp Dd j).comp (by fun_prop : Differentiable ℂ (fun t : ℂ => t • v))
  have L := ((hasDerivAt_id' (0 : ℂ)).mul_const (v j)).mul (dj 0).hasDerivAt
  have z := hasDerivAt_pi.mp hF j
  simp only [eq,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at z
  have Z (i : Fin n) : Sum.elim (0 : Cn m) (0 : Cn k) (e i) = 0 := by cases e i <;> rfl
  have h0 : v j * eval p.1 (d j) = 0 := by simpa [slice,Z] using L.unique z
  exact (mul_eq_zero.mp h0).resolve_right (hd j)


lemma dimBound {R : Type} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    (x : Fin m → R) (hx : maximalIdeal R = Ideal.span (Set.range x)) :
    ringKrullDim R ≤ m := by
  have H : (maximalIdeal R).height ≤ (m : ℕ∞) :=
    P103.Ch06.KrullHeight.height_bound R m x _ hx (maximalIdeal.isMaximal R).ne_top
      ⟨maximalIdeal R, inferInstance⟩ (by rw [Ideal.minimalPrimes_eq_subsingleton_self]; rfl)
  rw [← maximalIdeal_height_eq_ringKrullDim]
  exact_mod_cast H

lemma domainOfJets {R : Type} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    {φ : affinePolynomials m →+* R} (h : jets (maximalIdeal R) φ) : IsDomain R := by
  obtain ⟨F,_⟩ := completionOfJets h
  let f := F.symm.toRingHom.comp (algebraMap R (AdicCompletion (maximalIdeal R) R))
  have : IsDomain (MvPowerSeries (Fin m) ℂ) := NoZeroDivisors.to_isDomain _
  exact Function.Injective.isDomain f (F.symm.injective.comp
    (AdicCompletion.of_injective (maximalIdeal R) R))

/-- A proper further quotient of a domain would force the dimension to drop. -/
lemma compare {R : Type} [CommRing R] {I J : Ideal R} (h : I ≤ J)
    [IsDomain (R ⧸ I)] (hd : (m : WithBot ℕ∞) = ringKrullDim (R ⧸ J))
    (hb : ringKrullDim (R ⧸ I) ≤ m) : J = I := by
  refine le_antisymm (fun x hx => ?_) h
  by_contra hn
  have ne : Ideal.Quotient.mk I x ≠ 0 := mt Ideal.Quotient.eq_zero_iff_mem.mp hn
  have H := ringKrullDim_succ_le_of_surjective (Ideal.Quotient.factor h)
    (Ideal.Quotient.factor_surjective h) (mem_nonZeroDivisors_of_ne_zero ne)
    (show Ideal.Quotient.mk J x = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hx)
  rw [← hd] at H
  have impossible : m + 1 ≤ m := by exact_mod_cast H.trans hb
  omega

set_option maxHeartbeats 1000000 in
lemma full (g : Fin k → affinePolynomials n) (hg : ∀ j, g j ∈ p.2.val)
    (hd : (m : WithBot ℕ∞) = ringKrullDim (algebraicLocal p))
    (hz : system p e g 0 = 0)
    (hj : Function.Bijective (fderiv ℂ (fun w => system p e g (0,w)) 0)) :
    localEquations p = (Ideal.span (Set.range g)).map (algebraMap _ (ambientLocal p.1)) := by
  have le : Ideal.span (Set.range g) ≤ p.2.val :=
    Ideal.span_le.mpr (Set.range_subset_iff.mpr hg)
  -- First apply the jet theorem to the point cut out by the selected equations alone.
  let q : affinePoint n := ⟨p.1,_,le.trans p.2.property⟩
  have hn : localEquations q ≠ ⊤ :=
    ne_top_of_le_ne_top (maximalIdeal.isMaximal _).ne_top (equations_le q)
  have : Nontrivial (algebraicLocal q) := Ideal.Quotient.nontrivial_iff.mpr hn
  have : IsLocalRing (algebraicLocal q) :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk (localEquations q)) Ideal.Quotient.mk_surjective
  have hm : algIdeal q = maximalIdeal (algebraicLocal q) :=
    map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective
  have hjet : jets (R := algebraicLocal q) (m := m) (maximalIdeal (algebraicLocal q)) (params q e) := by
    rw [← hm]
    exact (formalParameters q e g rfl hz hj).2.2.2.1
  have : IsDomain (algebraicLocal q) := domainOfJets hjet
  apply compare (I := localEquations q) (J := localEquations p) (Ideal.map_mono le) hd
  apply dimBound (fun j : Fin m => params q e (X j))
  rw [← hm, algIdeal, generate q e g rfl hz hj, Ideal.map_sup, Ideal.map_quotient_self,
    sup_bot_eq, params_eq, Ideal.map_map, idealOfVars, Ideal.map_span, ← Set.range_comp]
  rfl

end Presentation
open Presentation

theorem smoothPresentation : PresentationSpec.smoothPresentation := by
  intro n p h
  obtain ⟨m,k,e,hd,H⟩ := chooseBlock p h
  obtain ⟨g,hg,hz,hj⟩ := equations p e H
  exact ⟨m,k,e,g,full p e g hg hd hz hj,hz,hj⟩

end JointExpansions.AN19
