import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_Frame
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_C02_04
import Mathlib.LinearAlgebra.Basis.SMul
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

open scoped BigOperators

namespace JointGeometry.Projective

variable {F V W : Type*} [Field F] [AddCommGroup V] [Module F V]
  [AddCommGroup W] [Module F W] {n : ℕ}

private theorem normalized_frame_basis
    {p : Fin (n + 2) → Projectivization F V} (hp : IsFrame p) :
    ∃ (b : Module.Basis (Fin (n + 1)) F V) (hs : (∑ i, b i) ≠ 0),
      (∀ i, Projectivization.mk F (b i) (b.ne_zero i) = p i.castSucc) ∧
      Projectivization.mk F (∑ i, b i) hs = p (Fin.last (n + 1)) := by
  classical
  rcases hp with ⟨_, hr, hind⟩
  let v : Fin (n + 1) → V := fun i => (p i.castSucc).rep
  have hv : LinearIndependent F v :=
    Projectivization.independent_iff.mp (hind Fin.castSuccEmb)
  have hcard : Fintype.card (Fin (n + 1)) = Module.finrank F V := by simp [hr]
  let b := basisOfLinearIndependentOfCardEqFinrank hv hcard
  have hb (i : Fin (n + 1)) : b i = (p i.castSucc).rep :=
    congrFun (coe_basisOfLinearIndependentOfCardEqFinrank hv hcard) i
  let x := (p (Fin.last (n + 1))).rep
  -- Omitting the i-th point still gives a spanning family. If the last
  -- representative had zero i-th coordinate, this family would lie in its kernel.
  have hc (i : Fin (n + 1)) : b.repr x i ≠ 0 := by
    intro hz
    let j := i.castSucc.succAboveEmb
    have hj : LinearIndependent F (fun k => (p (j k)).rep) :=
      Projectivization.independent_iff.mp (hind j)
    have hspan := hj.span_eq_top_of_card_eq_finrank hcard
    have hker : Submodule.span F (Set.range fun k => (p (j k)).rep) ≤
        LinearMap.ker (b.coord i) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨k, rfl⟩
      change b.repr (p (j k)).rep i = 0
      cases j_eq : j k using Fin.lastCases with
      | last => exact hz
      | cast a =>
        have hne : a ≠ i := by
          intro h
          subst a
          exact Fin.succAbove_ne i.castSucc k j_eq
        rw [← hb, b.repr_self_apply, ite_eq_right hne]
    have hi : b i ∈ LinearMap.ker (b.coord i) :=
      hker (hspan.symm ▸ Submodule.mem_top)
    change b.repr (b i) i = 0 at hi
    simp at hi
  let c := b.isUnitSMul (fun i => isUnit_iff_ne_zero.mpr (hc i))
  have hcx : (∑ i, c i) = x := by
    simpa only [c, Module.Basis.isUnitSMul_apply] using b.sum_repr x
  have hs : (∑ i, c i) ≠ 0 := hcx.symm ▸ (p (Fin.last (n + 1))).rep_nonzero
  refine ⟨c, hs, ?_, ?_⟩
  · intro i
    rw [← (p i.castSucc).mk_rep, Projectivization.mk_eq_mk_iff']
    exact ⟨b.repr x i, by simp only [c, Module.Basis.isUnitSMul_apply, hb]⟩
  · rw [← (p (Fin.last (n + 1))).mk_rep]
    exact (Projectivization.mk_eq_mk_iff' F _ _ _ _).mpr ⟨1, by rw [one_smul, hcx]⟩

private theorem exists_frame_linearEquiv
    {p : Fin (n + 2) → Projectivization F V} {q : Fin (n + 2) → Projectivization F W}
    (hp : IsFrame p) (hq : IsFrame q) :
    ∃ e : V ≃ₗ[F] W, ∀ i, projectivity e (p i) = q i := by
  obtain ⟨b, hb, hp₁, hp₂⟩ := normalized_frame_basis hp
  obtain ⟨c, hc, hq₁, hq₂⟩ := normalized_frame_basis hq
  let e := b.equiv c (Equiv.refl _)
  have he (i : Fin (n + 1)) : e (b i) = c i := b.equiv_apply i c _
  refine ⟨e, fun i => ?_⟩
  cases i using Fin.lastCases with
  | cast i =>
    rw [← hp₁ i, ← hq₁ i, projectivity_mk]
    exact (Projectivization.mk_eq_mk_iff' F _ _ _ _).mpr ⟨1, by rw [one_smul, he]⟩
  | last =>
    rw [← hp₂, ← hq₂, projectivity_mk]
    exact (Projectivization.mk_eq_mk_iff' F _ _ _ _).mpr ⟨1, by simp only [one_smul, map_sum, he]⟩

/-- The linear equivalences carrying one ordered frame to another
differ by a nonzero scalar. -/
theorem frame_linearEquiv_unique_up_to_scalar
    {p : Fin (n + 2) → Projectivization F V} {q : Fin (n + 2) → Projectivization F W}
    (hp : IsFrame p) (_hq : IsFrame q) (e f : V ≃ₗ[F] W)
    (he : ∀ i, projectivity e (p i) = q i)
    (hf : ∀ i, projectivity f (p i) = q i) :
    ∃ a : F, a ≠ 0 ∧ ∀ v, e v = a • f v := by
  classical
  obtain ⟨b, hs, hp₁, hp₂⟩ := normalized_frame_basis hp
  have hvec (i : Fin (n + 1)) : ∃ a : F, a • f (b i) = e (b i) := by
    have h := (he i.castSucc).trans (hf i.castSucc).symm
    rw [← hp₁ i, projectivity_mk, projectivity_mk] at h
    exact (Projectivization.mk_eq_mk_iff' F _ _ _ _).mp h
  choose a ha using hvec
  have h := (he (Fin.last (n + 1))).trans (hf (Fin.last (n + 1))).symm
  rw [← hp₂, projectivity_mk, projectivity_mk] at h
  obtain ⟨s, hsum⟩ := (Projectivization.mk_eq_mk_iff F _ _ _ _).mp h
  -- The two images of the last representative give a coefficient identity
  -- in the basis obtained by applying f to b.
  have hsum' : (∑ i, a i • b.map f i) = ∑ i, (s : F) • b.map f i := by
    simpa only [map_sum, Finset.smul_sum, Module.Basis.map_apply, ha, Units.smul_def]
      using hsum.symm
  have hcoeff (i : Fin (n + 1)) : a i = (s : F) := by
    simpa only [Module.Basis.repr_sum_self] using
      congrArg (fun v => (b.map f).repr v i) hsum'
  have heq : e.toLinearMap = (s : F) • f.toLinearMap := by
    apply b.ext
    intro i
    change e (b i) = (s : F) • f (b i)
    rw [← ha i, hcoeff i]
  exact ⟨s, s.ne_zero, fun v => LinearMap.congr_fun heq v⟩

/-- Two ordered frames of the same dimension determine a unique projectivity. -/
theorem unique_frame_projectivity
    {p : Fin (n + 2) → Projectivization F V} {q : Fin (n + 2) → Projectivization F W}
    (hp : IsFrame p) (hq : IsFrame q) :
    ∃! f : Projectivization F V → Projectivization F W,
      IsProjectivity f ∧ ∀ i, f (p i) = q i := by
  obtain ⟨e, he⟩ := exists_frame_linearEquiv hp hq
  refine ⟨projectivity e, ⟨⟨e, rfl⟩, he⟩, ?_⟩
  rintro _ ⟨⟨f, rfl⟩, hf⟩
  obtain ⟨a, _, ha⟩ := frame_linearEquiv_unique_up_to_scalar hp hq f e hf he
  change projectivity f = projectivity e
  funext x
  induction x using Projectivization.ind with
  | h v hv =>
    rw [projectivity_mk, projectivity_mk]
    exact (Projectivization.mk_eq_mk_iff' F _ _ _ _).mpr ⟨a, (ha v).symm⟩

end JointGeometry.Projective
