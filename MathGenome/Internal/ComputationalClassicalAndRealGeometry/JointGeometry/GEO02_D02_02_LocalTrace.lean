import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_D02_02_LocalTrace
import MathGenome.Internal.AlgebraCore.P103.Ch03.ArtinianProduct
import Mathlib.RingTheory.Trace.Basic

universe u v

namespace JointGeometry.LocalTrace

open JointGeometry.Specs.LocalTrace

theorem crtDecomposition : crtDecompositionType.{u, v} := by
  intro k T _ _ _ _
  have : IsArtinianRing T := IsArtinianRing.of_finite k T
  obtain ⟨hf, N, hN, hrad, hlocal, e, he⟩ :=
    P103.Ch03.ArtinianProduct.decomposition T
  have hnil : nilradical T = P103.Specs.Ch03.JacobsonRadical.radical T := by
    exact (IsArtinianRing.jacobson_eq_radical (⊥ : Ideal T)).symm.trans Ideal.jacobson_bot
  let eₐ : T ≃ₐ[k] ((m : MaximalSpectrum T) → T ⧸ m.asIdeal ^ N) :=
    AlgEquiv.ofRingEquiv (f := e) fun a => funext fun m => by
      rw [he, Ideal.Quotient.mk_algebraMap]
      rfl
  exact ⟨hf, N, hN, hnil ▸ hrad, fun m => ⟨(hlocal m).1, inferInstance⟩, eₐ, he⟩

private theorem nilpotent_of_factor_eq_zero
    {k : Type u} {T : Type v} [Field k] [CommRing T] [Algebra k T]
    (m : MaximalSpectrum T) {N : ℕ} (hN : 0 < N) {x : T ⧸ m.asIdeal ^ N}
    (hx : Ideal.Quotient.factorₐ k (Ideal.pow_le_self hN.ne') x = 0) :
    x ^ N = 0 := by
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
  have hy : y ∈ m.asIdeal := Ideal.Quotient.eq_zero_iff_mem.mp hx
  rw [← map_pow]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.pow_mem_pow hy N)

theorem residueTrace : residueTraceType.{u, v} := by
  intro k T _ _ _ _ _ m N hN
  have : m.asIdeal.IsMaximal := m.isMaximal
  let e : k ≃ₐ[k] (T ⧸ m.asIdeal) :=
    AlgEquiv.ofBijective (Algebra.ofId k _) IsAlgClosed.algebraMap_bijective_of_isIntegral
  refine ⟨e.symm, ?_⟩
  intro x
  dsimp only
  let f : (T ⧸ m.asIdeal ^ N) →ₐ[k] (T ⧸ m.asIdeal) :=
    Ideal.Quotient.factorₐ k (Ideal.pow_le_self hN.ne')
  let r := e.symm (f x)
  change IsNilpotent (x - algebraMap k _ r) ∧
    Algebra.trace k _ x = (Module.finrank k (T ⧸ m.asIdeal ^ N) : k) * r
  have hfr : f (algebraMap k (T ⧸ m.asIdeal ^ N) r) = f x := by
    rw [f.commutes]
    exact e.apply_symm_apply (f x)
  have hn : IsNilpotent (x - algebraMap k (T ⧸ m.asIdeal ^ N) r) := by
    refine ⟨N, nilpotent_of_factor_eq_zero (k := k) m hN ?_⟩
    change f (x - algebraMap k _ r) = 0
    rw [map_sub, hfr, sub_self]
  refine ⟨hn, ?_⟩
  have ht := (Algebra.isNilpotent_trace_of_isNilpotent (R := k) hn).eq_zero
  rw [map_sub, sub_eq_zero] at ht
  rw [ht, Algebra.trace_algebraMap, nsmul_eq_mul]

/-- Multiplication by a tuple supported on one factor has the trace of
multiplication on that factor. -/
private theorem trace_single
    {k : Type u} {ι : Type v} [Field k] [DecidableEq ι]
    {A : ι → Type*} [∀ i, CommRing (A i)] [∀ i, Algebra k (A i)]
    [∀ i, Module.Finite k (A i)] [Module.Finite k ((i : ι) → A i)]
    (i : ι) (a : A i) :
    Algebra.trace k ((j : ι) → A j) (Pi.single i a) = Algebra.trace k (A i) a := by
  let f : ((j : ι) → A j) →ₗ[k] A i :=
    (Algebra.lmul k (A i) a).comp (LinearMap.proj i)
  let g : A i →ₗ[k] ((j : ι) → A j) := LinearMap.single k A i
  have hfg : f.comp g = Algebra.lmul k (A i) a := by
    ext x
    simp [f, g]
  have hgf : g.comp f = Algebra.lmul k ((j : ι) → A j) (Pi.single i a) := by
    ext x j
    obtain rfl | h := eq_or_ne j i
    · simp [f, g]
    · simp [f, g, h]
  rw [Algebra.trace_apply, Algebra.trace_apply, ← hgf, ← hfg]
  exact LinearMap.trace_comp_comm' f g

theorem traceFormKernel : traceFormKernelType.{u, v} := by
  classical
  intro k T _ _ _ _ _ _
  obtain ⟨_, N, hN, _, hlocal, e, _⟩ := crtDecomposition k T
  let A (m : MaximalSpectrum T) := T ⧸ m.asIdeal ^ N
  have : ∀ m, Module.Finite k (A m) := fun m => (hlocal m).2
  have : Module.Finite k ((m : MaximalSpectrum T) → A m) :=
    Module.Finite.of_surjective e.toLinearEquiv.toLinearMap e.surjective
  ext x
  change Algebra.traceForm k T x = 0 ↔ IsNilpotent x
  constructor
  · intro hx
    refine ⟨N, e.injective ?_⟩
    rw [map_pow, map_zero]
    funext m
    change (e x m) ^ N = 0
    obtain ⟨r, hr⟩ := residueTrace k T m N hN
    -- Test the pairing against the identity of this factor inside the product.
    let y := e.symm (Pi.single m (1 : A m))
    have hxy : Algebra.trace k T (x * y) = 0 := DFunLike.congr_fun hx y
    have hblock : e (x * y) = Pi.single m (e x m) := by
      rw [map_mul]
      change e x * e (e.symm (Pi.single m (1 : A m))) = _
      rw [e.apply_symm_apply]
      funext j
      obtain rfl | hj := eq_or_ne j m
      · simp
      · simp [hj]
    have ht : Algebra.trace k (A m) (e x m) = 0 := by
      rw [← trace_single (A := A) m (e x m), ← hblock, Algebra.trace_eq_of_algEquiv, hxy]
    have : IsLocalRing (A m) := (hlocal m).1
    have hdim : (Module.finrank k (A m) : k) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Module.finrank_pos.ne')
    have hr0 := (mul_eq_zero.mp ((hr (e x m)).2.symm.trans ht)).resolve_left hdim
    apply nilpotent_of_factor_eq_zero (k := k) m hN
    exact r.injective (hr0.trans r.map_zero.symm)
  · intro hx
    ext y
    exact (Algebra.isNilpotent_trace_of_isNilpotent (R := k)
      ((Commute.all x y).isNilpotent_mul_right hx)).eq_zero

end JointGeometry.LocalTrace
