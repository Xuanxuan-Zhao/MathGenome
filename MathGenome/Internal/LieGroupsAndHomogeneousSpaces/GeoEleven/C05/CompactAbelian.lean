import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C05.CompactAbelian
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C02.AbelianClassification
import Batteries.Tactic.OpenPrivate

open Function Module Filter
open scoped ContDiff Manifold Topology GeoEleven.VectorGroup

namespace GeoEleven.C05

open private smooth_of_local_sections from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C02.AbelianClassification

private theorem fullLatticeBasis {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (Γ : AddSubgroup E) [DiscreteTopology Γ]
    (h : finrank ℤ Γ.toIntSubmodule = finrank ℝ E) :
    ∃ b : Basis (Fin (finrank ℝ E)) ℝ E,
      Submodule.span ℤ (Set.range b) = Γ.toIntSubmodule := by
  let W := Submodule.span ℝ (Γ : Set E)
  obtain ⟨hr, b, hb⟩ := C02.discreteLattice Γ
  have hdim : finrank ℝ W = finrank ℝ E := hr.symm.trans h
  have htop : W = ⊤ := Submodule.eq_top_of_finrank_eq hdim
  let e : W ≃ₗ[ℝ] E := (LinearEquiv.ofEq W ⊤ htop).trans Submodule.topEquiv
  let b' := (b.map e).reindex (finCongr hdim)
  refine ⟨b', ?_⟩
  rw [show Set.range b' = Set.range (fun i => (b i : E)) from ?_, hb]
  rw [show Set.range b' = Set.range (b.map e) from Basis.range_reindex _ _]
  rfl

/-- Local inverses of the two period maps compare the quotient charts with the
standard circle charts. -/
private theorem circleComparison [ChartedSpace (EuclideanSpace ℝ (Fin 1)) UnitAddCircle]
    (hq : IsLocalDiffeomorph 𝓘(ℝ, ℝ) (𝓡 1) ∞ (fun t : ℝ => (t : UnitAddCircle))) :
    ∃ e : Diffeomorph (𝓡 1) (𝓡 1) UnitAddCircle Circle ∞,
      ∀ x y, e (x + y) = e x * e y := by
  let q : ℝ → UnitAddCircle := fun t => (t : UnitAddCircle)
  let p : ℝ → Circle := fun t => (CirclePeriod.periodMap t).toMul
  let e := CirclePeriod.quotientHomeomorph
  have he (t : ℝ) : e (q t) = p t := CirclePeriod.quotientHomeomorph_mk t
  have hqsurj : Surjective q :=
    QuotientAddGroup.mk_surjective (s := AddSubgroup.zmultiples (1 : ℝ))
  obtain ⟨_, _, hpSmooth, hp⟩ := CirclePeriod.periodMapProperties
  have hpsurj : Surjective p := fun z => by
    obtain ⟨t, ht⟩ := hqsurj (e.symm z)
    exact ⟨t, by rw [← he, ht, e.apply_symm_apply]⟩
  have hForward : ContMDiff (𝓡 1) (𝓡 1) ∞ e := by
    apply smooth_of_local_sections (I := 𝓘(ℝ, ℝ)) (f := q)
    · intro z
      obtain ⟨t, rfl⟩ := hqsurj z
      exact ⟨(hq t).localInverse, (hq t).contMDiffAt_localInverse,
        (hq t).localInverse_eventuallyEq_right⟩
    · rwa [show (e : UnitAddCircle → Circle) ∘ q = p from funext he]
  have hBackward : ContMDiff (𝓡 1) (𝓡 1) ∞ e.symm := by
    apply smooth_of_local_sections (I := 𝓘(ℝ, ℝ)) (f := p)
    · intro z
      obtain ⟨t, rfl⟩ := hpsurj z
      exact ⟨(hp t).localInverse, (hp t).contMDiffAt_localInverse,
        (hp t).localInverse_eventuallyEq_right⟩
    · rw [show (e.symm : Circle → UnitAddCircle) ∘ p = q from
        funext fun t => by simp only [Function.comp_apply, ← he, e.symm_apply_apply]]
      exact hq.contMDiff
  exact ⟨⟨e.toEquiv, hForward, hBackward⟩, CirclePeriod.quotientHomeomorph_add⟩

private theorem circleProduct {E T : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace T] [ChartedSpace E T] [Mul T]
    [ChartedSpace (EuclideanSpace ℝ (Fin 1)) UnitAddCircle]
    {n r : ℕ} (hr : r = n)
    (hq : IsLocalDiffeomorph 𝓘(ℝ, ℝ) (𝓡 1) ∞ (fun t : ℝ => (t : UnitAddCircle)))
    (hd : ∃ d : Diffeomorph 𝓘(ℝ, E)
        (𝓘(ℝ, Fin (n - r) → ℝ).prod (ModelWithCorners.pi (fun _ : Fin r => 𝓡 1)))
        T ((Fin (n - r) → ℝ) × (Fin r → UnitAddCircle)) ∞,
      ∀ x y, d (x * y) = d x + d y) :
    ∃ d : Diffeomorph 𝓘(ℝ, E) (ModelWithCorners.pi (fun _ : Fin n => 𝓡 1))
        T (Fin n → Circle) ∞,
      ∀ x y, d (x * y) = d x * d y := by
  subst r
  rw [Nat.sub_self] at hd
  obtain ⟨d, hd⟩ := hd
  obtain ⟨e, he⟩ := circleComparison hq
  let P := (Fin 0 → ℝ) × (Fin n → UnitAddCircle)
  let S := Fin n → Circle
  let J := ModelWithCorners.pi (fun _ : Fin n => 𝓡 1)
  let K := 𝓘(ℝ, Fin 0 → ℝ).prod J
  let a : P ≃ S :=
    { toFun := fun z i => e (z.2 i)
      invFun := fun z => (0, fun i => e.symm (z i))
      left_inv := fun z => Prod.ext (Subsingleton.elim _ _) (funext fun i => e.symm_apply_apply _)
      right_inv := fun z => funext fun i => e.apply_symm_apply _ }
  have ha : ContMDiff K J ∞ a :=
    contMDiff_pi_iff.mpr fun i =>
      e.contMDiff.comp ((contMDiff_apply (i := i)).comp contMDiff_snd)
  have hai : ContMDiff J K ∞ a.symm :=
    contMDiff_const.prodMk (contMDiff_pi_iff.mpr fun i =>
      e.symm.contMDiff.comp (contMDiff_apply (i := i)))
  let A : Diffeomorph K J P S ∞ := ⟨a, ha, hai⟩
  refine ⟨d.trans A, fun x y => ?_⟩
  funext i
  change e ((d (x * y)).2 i) = e ((d x).2 i) * e ((d y).2 i)
  rw [hd]
  exact he _ _

/-- The exponential and period lattice of a compact connected abelian Lie group. -/
theorem compactAbelian : Specs.GeoEleven.CompactAbelian.compactAbelianType := by
  intro E T _ _ _ _ _ _ _ _ _ _ _ hcompact
  obtain ⟨f, hf, hquot, _, hr, c, _, hcircle, hd⟩ :=
    C02.abelianClassification (E := E) (G := T)
  obtain ⟨g, hg, hsmooth, hsurj, hdiscrete⟩ :=
    AbelianExponential.exists_expHom (E := E) (G := T)
  have hfg : f = g := MonoidHom.ext fun x => (hf x.toAdd).trans (hg x.toAdd).symm
  subst g
  let : DiscreteTopology f.ker.toAddSubgroup' := hdiscrete
  let := c
  exact ⟨f, hf, hsmooth, hsurj, hdiscrete, fullLatticeBasis _ (hr hcompact), hquot,
    circleProduct (hr hcompact) hcircle hd⟩

end GeoEleven.C05
