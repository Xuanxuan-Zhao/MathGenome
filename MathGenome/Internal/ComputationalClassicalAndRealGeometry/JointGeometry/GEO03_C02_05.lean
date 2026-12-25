import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_C02_04
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_C02_05
import Mathlib.Tactic.Ring

namespace JointGeometry.Projective

variable {F V W X : Type*} [Field F] [AddCommGroup V] [Module F V]
  [AddCommGroup W] [Module F W] [AddCommGroup X] [Module F X]

abbrev lineTripleTarget := @CrossRatioSpec.lineTripleTarget
abbrev NormalizesLineTriple := @CrossRatioSpec.NormalizesLineTriple
noncomputable abbrev normalizeLineTriple := @CrossRatioSpec.normalizeLineTriple
noncomputable abbrev crossRatio := @CrossRatioSpec.crossRatio
abbrev lineDet := @CrossRatioSpec.lineDet

private theorem triple_isFrame (hV : Module.finrank F V = 2)
    (p : Fin 3 → Projectivization F V) (hp : Function.Injective p) : IsFrame (n := 1) p := by
  refine ⟨by decide, hV, fun i => ?_⟩
  have h : p ∘ i = ![p (i 0), p (i 1)] :=
    funext (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩)
  rw [h, Projectivization.independent_pair_iff_ne]
  exact fun he => (by decide : (0 : Fin 2) ≠ 1) (i.injective (hp he))

private theorem coordinate_finrank : Module.finrank F (Fin 2 → F) = 2 := by
  simp

private theorem lineTripleTarget_injective :
    Function.Injective (@lineTripleTarget F _) := by
  let values : Fin 3 → Option F := ![none, some 0, some 1]
  have hv : lineTripleTarget = linePoint ∘ values := by
    funext i
    fin_cases i <;> rfl
  rw [hv]
  apply linePoint_bijective.injective.comp
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [values]
  · exact zero_ne_one (Option.some.inj h)
  · exact one_ne_zero (Option.some.inj h)

/-- Three distinct points uniquely determine the projectivity to infinity, zero and one. -/
theorem unique_line_triple_projectivity (hV : Module.finrank F V = 2)
    (p : Fin 3 → Projectivization F V) (hp : Function.Injective p) :
    ∃! f, NormalizesLineTriple p f :=
  unique_frame_projectivity (triple_isFrame hV p hp)
    (triple_isFrame coordinate_finrank lineTripleTarget lineTripleTarget_injective)

theorem normalizeLineTriple_spec (hV : Module.finrank F V = 2)
    (p : Fin 3 → Projectivization F V) (hp : Function.Injective p) :
    NormalizesLineTriple p (normalizeLineTriple p) := by
  classical
  have h := (unique_line_triple_projectivity hV p hp).exists
  unfold normalizeLineTriple CrossRatioSpec.normalizeLineTriple
  rw [dite_eq_left h]
  exact h.choose_spec

/-- The definition evaluates the fourth point by any projectivity normalizing the triple. -/
theorem crossRatio_at_normalization (hV : Module.finrank F V = 2)
    (p : Fin 3 → Projectivization F V) (hp : Function.Injective p)
    (f : Projectivization F V → Projectivization F (Fin 2 → F))
    (hf : NormalizesLineTriple p f) (d : Projectivization F V) :
    linePoint (crossRatio p d) = f d := by
  have he := (unique_line_triple_projectivity hV p hp).unique
    (normalizeLineTriple_spec hV p hp) hf
  change linePoint (crossRatio p d) = _
  rw [← he]
  exact @Function.invFun_eq _ _ ⟨none⟩ _ _ (linePoint_bijective.surjective _)

theorem crossRatio_finite (hV : Module.finrank F V = 2)
    (q : Fin 4 → Projectivization F V) (hq : Function.Injective q) :
    ∃ t : F, t ≠ 0 ∧ t ≠ 1 ∧ crossRatio (q ∘ Fin.castSucc) (q (Fin.last 3)) = some t := by
  let p := q ∘ (Fin.castSucc : Fin 3 → Fin 4)
  have hp : Function.Injective p := hq.comp (Fin.castSucc_injective 3)
  have hn := normalizeLineTriple_spec hV p hp
  have he := crossRatio_at_normalization hV p hp _ hn (q (Fin.last 3))
  have hinj : Function.Injective (normalizeLineTriple p) := by
    obtain ⟨e, heq⟩ := hn.1
    rw [← heq]
    exact (projectivity_bijective e).injective
  have hd (i : Fin 3) : linePoint (crossRatio p (q (Fin.last 3))) ≠ lineTripleTarget i := by
    rw [he]
    change normalizeLineTriple p (q (Fin.last 3)) ≠ CrossRatioSpec.lineTripleTarget i
    rw [← hn.2 i]
    exact fun h => Fin.castSucc_ne_last i (hq (hinj h)).symm
  change ∃ t : F, t ≠ 0 ∧ t ≠ 1 ∧ crossRatio p (q (Fin.last 3)) = some t
  cases hv : (crossRatio p (q (Fin.last 3)) : Option F) with
  | none => exact False.elim (hd 0 (congrArg linePoint hv))
  | some t =>
    refine ⟨t, ?_, ?_, rfl⟩
    · rintro rfl
      exact hd 1 (congrArg linePoint hv)
    · rintro rfl
      exact hd 2 (congrArg linePoint hv)

private theorem projectivity_trans (e : V ≃ₗ[F] W) (f : W ≃ₗ[F] X)
    (p : Projectivization F V) :
    projectivity (e.trans f) p = projectivity f (projectivity e p) := by
  induction p using Projectivization.ind with
  | h v hv => simp [LinearEquiv.trans_apply]

private theorem projectivity_symm_apply_apply (e : V ≃ₗ[F] W) (p : Projectivization F V) :
    projectivity e.symm (projectivity e p) = p := by
  induction p using Projectivization.ind with
  | h v hv => simp

/-- A projectivity preserves the extended cross-ratio even for repeated fourth points. -/
theorem crossRatio_invariant
    (hV : Module.finrank F V = 2) (hW : Module.finrank F W = 2)
    (p : Fin 3 → Projectivization F V) (hp : Function.Injective p)
    (e : V ≃ₗ[F] W) (d : Projectivization F V) :
    crossRatio (projectivity e ∘ p) (projectivity e d) = crossRatio p d := by
  let q := projectivity e ∘ p
  have hq : Function.Injective q := (projectivity_bijective e).injective.comp hp
  have hn := normalizeLineTriple_spec hW q hq
  obtain ⟨g, hg⟩ := hn.1
  change projectivity g = normalizeLineTriple q at hg
  have hc : NormalizesLineTriple p (projectivity (e.trans g)) :=
    ⟨⟨_, rfl⟩, fun i => by rw [projectivity_trans, hg]; exact hn.2 i⟩
  apply linePoint_bijective.injective
  rw [crossRatio_at_normalization hW q hq _ hn,
    crossRatio_at_normalization hV p hp _ hc, projectivity_trans, hg]

theorem quadruple_projectivity_iff
    (hV : Module.finrank F V = 2) (hW : Module.finrank F W = 2)
    (p : Fin 4 → Projectivization F V) (q : Fin 4 → Projectivization F W)
    (hp : Function.Injective p) (hq : Function.Injective q) :
    (∃ f : Projectivization F V → Projectivization F W,
      IsProjectivity f ∧ ∀ i, f (p i) = q i) ↔
    crossRatio (p ∘ Fin.castSucc) (p (Fin.last 3)) =
      crossRatio (q ∘ Fin.castSucc) (q (Fin.last 3)) := by
  have hp' := hp.comp (Fin.castSucc_injective (n := 3))
  have hq' := hq.comp (Fin.castSucc_injective (n := 3))
  constructor
  · rintro ⟨_, ⟨e, rfl⟩, he⟩
    have ht : projectivity e ∘ (p ∘ Fin.castSucc) = q ∘ Fin.castSucc :=
      funext fun i => he i.castSucc
    simpa only [ht, he] using
      (crossRatio_invariant hV hW (p ∘ Fin.castSucc) hp' e (p (Fin.last 3))).symm
  · intro h
    obtain ⟨⟨e, he⟩, hpN⟩ := normalizeLineTriple_spec hV (p ∘ Fin.castSucc) hp'
    obtain ⟨⟨f, hf⟩, hqN⟩ := normalizeLineTriple_spec hW (q ∘ Fin.castSucc) hq'
    change projectivity e = normalizeLineTriple (p ∘ Fin.castSucc) at he
    change projectivity f = normalizeLineTriple (q ∘ Fin.castSucc) at hf
    have hN₁ : NormalizesLineTriple (p ∘ Fin.castSucc) (projectivity e) :=
      ⟨⟨e, rfl⟩, by simpa only [he] using hpN⟩
    have hN₂ : NormalizesLineTriple (q ∘ Fin.castSucc) (projectivity f) :=
      ⟨⟨f, rfl⟩, by simpa only [hf] using hqN⟩
    refine ⟨projectivity (e.trans f.symm), ⟨_, rfl⟩, fun i => ?_⟩
    have hi : projectivity e (p i) = projectivity f (q i) := by
      cases i using Fin.lastCases with
      | cast j => exact (hN₁.2 j).trans (hN₂.2 j).symm
      | last => simpa only [crossRatio_at_normalization hV _ hp' _ hN₁,
          crossRatio_at_normalization hW _ hq' _ hN₂] using congrArg linePoint h
    rw [projectivity_trans, hi, projectivity_symm_apply_apply]

/-- The inclusion of a vector subspace induces a bijection from its projectivization
onto its ambient projective point set. -/
theorem projectivization_submodule_bijOn (U : Submodule F V) :
    Set.BijOn (Projectivization.map U.subtype U.subtype_injective) Set.univ (pointSet U) := by
  refine ⟨?_, (Projectivization.map_injective U.subtype U.subtype_injective).injOn, ?_⟩
  · intro p _
    induction p using Projectivization.ind with
    | h v hv =>
      change (Projectivization.map U.subtype U.subtype_injective
        (Projectivization.mk F v hv)).submodule ≤ U
      rw [Projectivization.map_mk, Projectivization.submodule_mk, Submodule.span_singleton_le_iff_mem]
      exact v.property
  · intro p hp
    induction p using Projectivization.ind with
    | h v hv =>
      change (Projectivization.mk F v hv).submodule ≤ U at hp
      rw [Projectivization.submodule_mk, Submodule.span_singleton_le_iff_mem] at hp
      have hv' : (⟨v, hp⟩ : U) ≠ 0 := fun h => hv (congrArg Subtype.val h)
      refine ⟨Projectivization.mk F ⟨v, hp⟩ hv', Set.mem_univ _, ?_⟩
      rw [Projectivization.map_mk]
      rfl

theorem crossRatio_on_line (U : Submodule F V) (hU : IsLine U)
    (b : Module.Basis (Fin 2) F U) (p : Fin 3 → Projectivization F U)
    (hp : Function.Injective p) (d : Projectivization F U) :
    crossRatio (projectivity b.equivFun ∘ p) (projectivity b.equivFun d) = crossRatio p d :=
  crossRatio_invariant hU coordinate_finrank p hp b.equivFun d

private def coordinateDet (x y : Fin 2 → F) : F :=
  x 0 * y 1 - x 1 * y 0

private theorem coordinateDet_smul (a b : F) (x y : Fin 2 → F) :
    coordinateDet (a • x) (b • y) = (a * b) * coordinateDet x y := by
  simp only [coordinateDet, Pi.smul_apply, smul_eq_mul]
  ring

private theorem coordinate_expansion (x : Fin 2 → F) :
    x 0 • ![1, 0] + x 1 • ![0, 1] = x := by
  funext i
  fin_cases i <;> simp

private theorem coordinateDet_map (L : (Fin 2 → F) →ₗ[F] (Fin 2 → F))
    (x y : Fin 2 → F) :
    coordinateDet (L x) (L y) =
      coordinateDet (L ![1, 0]) (L ![0, 1]) * coordinateDet x y := by
  have h (z : Fin 2 → F) :
      L z = z 0 • L ![1, 0] + z 1 • L ![0, 1] := by
    rw [← map_smul, ← map_smul, ← map_add, coordinate_expansion]
  conv_lhs => rw [h x, h y]
  simp only [coordinateDet, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- The determinant quotient in any basis, for arbitrary nonzero representatives
of four distinct points. Both denominator determinants are nonzero. -/
theorem crossRatio_determinant (b : Module.Basis (Fin 2) F V)
    (v : Fin 4 → V) (hv : ∀ i, v i ≠ 0) :
    let q := fun i => Projectivization.mk F (v i) (hv i)
    Function.Injective q →
    lineDet b (v 0) (v 3) ≠ 0 ∧ lineDet b (v 1) (v 2) ≠ 0 ∧
      crossRatio (q ∘ Fin.castSucc) (q (Fin.last 3)) =
        some (lineDet b (v 1) (v 3) * lineDet b (v 0) (v 2) /
          (lineDet b (v 0) (v 3) * lineDet b (v 1) (v 2))) := by
  classical
  intro q hq
  have hV : Module.finrank F V = 2 := by simp [Module.finrank_eq_card_basis b]
  let p := q ∘ (Fin.castSucc : Fin 3 → Fin 4)
  have hp : Function.Injective p := hq.comp (Fin.castSucc_injective 3)
  obtain ⟨t, _, _, ht⟩ := crossRatio_finite hV q hq
  obtain ⟨⟨e, he⟩, hcoords⟩ := normalizeLineTriple_spec hV p hp
  change projectivity e = normalizeLineTriple p at he
  have hn : NormalizesLineTriple p (projectivity e) :=
    ⟨⟨e, rfl⟩, by simpa only [he] using hcoords⟩
  have hlast := crossRatio_at_normalization hV p hp _ hn (q (Fin.last 3))
  change crossRatio p (q (Fin.last 3)) = some t at ht
  rw [ht] at hlast
  let u : Fin 4 → Fin 2 → F := ![![0, 1], ![1, 0], ![1, 1], ![1, t]]
  have hu (i : Fin 4) : u i ≠ 0 := by
    intro h
    fin_cases i
    · exact one_ne_zero (congrFun h 1)
    · exact one_ne_zero (congrFun h 0)
    · exact one_ne_zero (congrFun h 0)
    · exact one_ne_zero (congrFun h 0)
  have huq (i : Fin 4) : projectivity e (q i) = Projectivization.mk F (u i) (hu i) := by
    fin_cases i
    · exact hn.2 0
    · exact hn.2 1
    · exact hn.2 2
    · exact hlast.symm
  have hs (i : Fin 4) : ∃ a : Fˣ, a • u i = e (v i) := by
    have hi := huq i
    change projectivity e (Projectivization.mk F (v i) (hv i)) = _ at hi
    rwa [projectivity_mk, Projectivization.mk_eq_mk_iff] at hi
  choose a ha using hs
  let L := (b.equivFun.symm.trans e).toLinearMap
  let k := coordinateDet (L ![1, 0]) (L ![0, 1])
  have hscale (i j : Fin 4) :
      k * lineDet b (v i) (v j) =
        ((a i : F) * (a j : F)) * coordinateDet (u i) (u j) := by
    have hh := coordinateDet_map L (b.equivFun (v i)) (b.equivFun (v j))
    have happly (x : V) : L (b.equivFun x) = e x := by
      simp [L, LinearEquiv.trans_apply]
    rw [happly, happly, ← ha i, ← ha j] at hh
    rw [Units.smul_def, Units.smul_def, coordinateDet_smul] at hh
    simpa only [k, lineDet, CrossRatioSpec.lineDet, coordinateDet, Module.Basis.equivFun_apply]
      using hh.symm
  have hac : k * lineDet b (v 0) (v 2) = -((a 0 : F) * (a 2 : F)) := by
    simpa [coordinateDet, u] using hscale 0 2
  have had : k * lineDet b (v 0) (v 3) = -((a 0 : F) * (a 3 : F)) := by
    simpa [coordinateDet, u] using hscale 0 3
  have hbc : k * lineDet b (v 1) (v 2) = (a 1 : F) * (a 2 : F) := by
    simpa [coordinateDet, u] using hscale 1 2
  have hbd : k * lineDet b (v 1) (v 3) = ((a 1 : F) * (a 3 : F)) * t := by
    simpa [coordinateDet, u] using hscale 1 3
  have hk : k ≠ 0 := by
    intro h
    rw [h, zero_mul] at hbc
    exact (mul_ne_zero (a 1).ne_zero (a 2).ne_zero) hbc.symm
  have hd₁ : lineDet b (v 0) (v 3) ≠ 0 := by
    intro h
    rw [h, mul_zero] at had
    exact (neg_ne_zero.mpr (mul_ne_zero (a 0).ne_zero (a 3).ne_zero)) had.symm
  have hd₂ : lineDet b (v 1) (v 2) ≠ 0 := by
    intro h
    rw [h, mul_zero] at hbc
    exact (mul_ne_zero (a 1).ne_zero (a 2).ne_zero) hbc.symm
  refine ⟨hd₁, hd₂, ht.trans (congrArg some ?_)⟩
  apply (eq_div_iff (mul_ne_zero hd₁ hd₂)).mpr
  apply mul_left_cancel₀ (mul_ne_zero hk hk)
  calc
    (k * k) * (t * (lineDet b (v 0) (v 3) * lineDet b (v 1) (v 2))) =
        t * ((k * lineDet b (v 0) (v 3)) * (k * lineDet b (v 1) (v 2))) := by ring
    _ = (k * lineDet b (v 1) (v 3)) * (k * lineDet b (v 0) (v 2)) := by
      rw [had, hbc, hbd, hac]
      ring
    _ = (k * k) * (lineDet b (v 1) (v 3) * lineDet b (v 0) (v 2)) := by ring

end JointGeometry.Projective
