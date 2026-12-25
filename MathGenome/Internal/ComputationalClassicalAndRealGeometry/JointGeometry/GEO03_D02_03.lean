import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_D02_03
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_D02_02
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_C02_05
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_StandardConic
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_PascalDet
import Batteries.Tactic.OpenPrivate

namespace JointGeometry.Pascal

open PascalSixPointSpec Projective Quadrics
open StandardConicSpec (parametrization standardLocus standardEval)
open private projectivity_trans projectivity_symm_apply_apply from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_C02_05

variable {F : Type*} [Field F]

private abbrev Vec (F : Type*) := Fin 3 → F

private theorem normalizeParameters
    (q : Fin 5 → Projectivization F (Fin 2 → F)) (hq : Function.Injective q) :
    ∃ (g : (Fin 2 → F) ≃ₗ[F] (Fin 2 → F)) (u v : F),
      u ≠ 0 ∧ u ≠ 1 ∧ v ≠ 0 ∧ v ≠ 1 ∧ u ≠ v ∧
      ∀ i, projectivity g (q i) =
        FrameSpec.linePoint (![none, some 0, some 1, some u, some v] i) := by
  let inc := Fin.castLEEmb (by decide : 3 ≤ 5)
  obtain ⟨f, ⟨⟨g, rfl⟩, hg⟩, _⟩ :=
    unique_line_triple_projectivity (by simp) (q ∘ inc) (hq.comp inc.injective)
  have hvalues (i : Fin 5) : ∃ t : Option F,
      FrameSpec.linePoint t = projectivity g (q i) := linePoint_bijective.surjective _
  choose t ht using hvalues
  have htinj : Function.Injective t := by
    intro i j hij
    apply hq
    apply (projectivity_bijective g).injective
    rw [← ht i, ← ht j, hij]
  have ht0 : t 0 = none := linePoint_bijective.injective ((ht 0).trans (hg 0))
  have ht1 : t 1 = some 0 := linePoint_bijective.injective ((ht 1).trans (hg 1))
  have ht2 : t 2 = some 1 := linePoint_bijective.injective ((ht 2).trans (hg 2))
  have h3 : t 3 ≠ none := ht0 ▸ htinj.ne (by decide : (3 : Fin 5) ≠ 0)
  have h4 : t 4 ≠ none := ht0 ▸ htinj.ne (by decide : (4 : Fin 5) ≠ 0)
  obtain ⟨u, hu⟩ := Option.ne_none_iff_exists'.1 h3
  obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 h4
  have h31 := htinj.ne (by decide : (3 : Fin 5) ≠ 1)
  have h32 := htinj.ne (by decide : (3 : Fin 5) ≠ 2)
  have h41 := htinj.ne (by decide : (4 : Fin 5) ≠ 1)
  have h42 := htinj.ne (by decide : (4 : Fin 5) ≠ 2)
  have h34 := htinj.ne (by decide : (3 : Fin 5) ≠ 4)
  refine ⟨g, u, v, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [hu, ht1] using h31
  · simpa [hu, ht2] using h32
  · simpa [hv, ht1] using h41
  · simpa [hv, ht2] using h42
  · simpa [hu, hv] using h34
  · intro i
    rw [← ht i]
    congr 1
    fin_cases i
    · exact ht0
    · exact ht1
    · exact ht2
    · exact hu
    · exact hv

private theorem parametersOnConic
    (E : ProjectiveEquation F (Fin 3)) (h2 : (2 : F) ≠ 0)
    (hE : IsNonsingular E.rep)
    (p : Fin 5 → Projectivization F (Vec F)) (hp : Function.Injective p)
    (hvan : ∀ i, p i ∈ projectiveLocus E) :
    ∃ (T : Vec F ≃ₗ[F] Vec F) (u v : F),
      u ≠ 0 ∧ u ≠ 1 ∧ v ≠ 0 ∧ v ≠ 1 ∧ u ≠ v ∧
      (∀ i, projectivity T
        (parametrization (FrameSpec.linePoint (![none, some 0, some 1, some u, some v] i))) =
          p i) ∧
      ∀ q, projectivity T q ∈ projectiveLocus E ↔ q ∈ standardLocus F := by
  obtain ⟨e, _, _, _, he⟩ := StandardConic.normal_form h2 E.rep hE ⟨p 0, hvan 0⟩
  have hparam (i : Fin 5) : ∃ q, projectivity e (parametrization q) = p i := by
    obtain ⟨r, hr⟩ := (projectivity_bijective e).surjective (p i)
    have hm := (he r).1 (show projectivity e r ∈ projectiveLocus E by rw [hr]; exact hvan i)
    rw [← StandardConic.parametrization_bijective.2] at hm
    obtain ⟨q, rfl⟩ := hm
    exact ⟨q, hr⟩
  choose q hq using hparam
  have hqi : Function.Injective q := fun i j h => hp (by rw [← hq i, ← hq j, h])
  obtain ⟨g, u, v, hu0, hu1, hv0, hv1, huv, hg⟩ := normalizeParameters q hqi
  obtain ⟨G, _, _, hG⟩ := StandardConic.parameter_change g
  refine ⟨G.symm.trans e, u, v, hu0, hu1, hv0, hv1, huv, ?_, ?_⟩
  · intro i
    rw [← hg i, ← hG, projectivity_trans, projectivity_symm_apply_apply, hq]
  · intro r
    rw [projectivity_trans]
    change ProjectiveSpec.projectivity e (projectivity G.symm r) ∈
      QuadricsSpec.zeroLocus E.rep ↔ r ∈ standardLocus F
    rw [he]
    have hForward (s : Projectivization F (Vec F)) (hs : s ∈ standardLocus F) :
        projectivity G s ∈ standardLocus F := by
      rw [← StandardConic.parametrization_bijective.2] at hs ⊢
      obtain ⟨w, rfl⟩ := hs
      exact ⟨projectivity g w, (hG w).symm⟩
    have hGinv (s : Projectivization F (Vec F)) :
        projectivity G (projectivity G.symm s) = s := by
      simpa only [LinearEquiv.symm_symm] using projectivity_symm_apply_apply G.symm s
    constructor
    · intro hr
      simpa only [hGinv] using hForward _ hr
    · intro hr
      rw [← StandardConic.parametrization_bijective.2] at hr ⊢
      obtain ⟨w, rfl⟩ := hr
      refine ⟨projectivity g.symm w, ?_⟩
      apply (projectivity_bijective G).injective
      calc
        _ = parametrization (projectivity g (projectivity g.symm w)) := hG _
        _ = parametrization w := congrArg parametrization (by
          simpa only [LinearEquiv.symm_symm] using projectivity_symm_apply_apply g.symm w)
        _ = _ := (hGinv _).symm

private theorem submodule_projectivity (T : Vec F ≃ₗ[F] Vec F)
    (q : Projectivization F (Vec F)) :
    (projectivity T q).submodule = Submodule.orderIsoMapComap T q.submodule := by
  induction q using Projectivization.ind with
  | h a ha =>
    rw [projectivity_mk, Projectivization.submodule_mk, Projectivization.submodule_mk]
    change Submodule.span F {T a} = (Submodule.span F {a}).map T.toLinearMap
    rw [Submodule.map_span, Set.image_singleton]
    rfl

private def tripleEmbedding (i j k : Fin 6) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    Fin 3 ↪ Fin 6 where
  toFun := ![i, j, k]
  inj' := by
    intro m n h
    fin_cases m <;> fin_cases n <;> simp_all

private theorem generalPosition_in_chart
    (p : Fin 6 → Projectivization F (Vec F)) (hp : Function.Injective p)
    (hline : ∀ i : Fin 3 ↪ Fin 6, ∀ L : Submodule F (Vec F),
      IsLine L → ¬ ∀ j, p (i j) ∈ pointSet L)
    (T : Vec F ≃ₗ[F] Vec F) (a : Fin 6 → Vec F) (ha : ∀ i, a i ≠ 0)
    (hspan : ∀ i, (p i).submodule = Submodule.orderIsoMapComap T (Submodule.span F {a i})) :
    InGeneralPosition a := by
  refine ⟨ha, ?_, ?_⟩
  · intro i j h
    apply hp (Projectivization.submodule_injective ?_)
    rw [hspan, hspan]
    exact congrArg (Submodule.orderIsoMapComap T) h
  · intro i j k hij hik hjk ⟨L, hL, hm⟩
    let φ := Submodule.orderIsoMapComap T
    have hφL : IsLine (φ L) := (T.finrank_map_eq L).trans hL
    apply hline (tripleEmbedding i j k hij hik hjk) (φ L) hφL
    intro n
    change (p (tripleEmbedding i j k hij hik hjk n)).submodule ≤ φ L
    rw [hspan]
    apply φ.monotone
    rw [Submodule.span_singleton_le_iff_mem]
    change a (![i, j, k] n) ∈ L
    fin_cases n
    · exact hm 0
    · exact hm 1
    · exact hm 2

private theorem criterionInChart
    (p : Fin 6 → Projectivization F (Vec F)) (hp : Function.Injective p)
    (hline : ∀ i : Fin 3 ↪ Fin 6, ∀ L : Submodule F (Vec F),
      IsLine L → ¬ ∀ j, p (i j) ∈ pointSet L)
    (T : Vec F ≃ₗ[F] Vec F) (u v x y z : F)
    (hu0 : u ≠ 0) (hu1 : u ≠ 1) (hv0 : v ≠ 0) (hv1 : v ≠ 1) (huv : u ≠ v)
    (ha : ∀ i, vertices u v x y z i ≠ 0)
    (hpa : ∀ i, projectivity T (Projectivization.mk F (vertices u v x y z i) (ha i)) = p i) :
    (∀ i, ∃ q : Projectivization F (Vec F), q.submodule = oppositeMeets p i) ∧
    ((∃ L : Submodule F (Vec F), IsLine L ∧ ∀ i, oppositeMeets p i ≤ L) ↔ x * z = y ^ 2) := by
  let a := vertices u v x y z
  let φ := Submodule.orderIsoMapComap T
  have hspan (i) : (p i).submodule = φ (Submodule.span F {a i}) := by
    rw [← hpa i, submodule_projectivity, Projectivization.submodule_mk]
  have hmeets (i) : oppositeMeets p i = φ (oppositeSideMeets a i) := by
    have hpair (i j k l : Fin 6) :
        ((p i).submodule ⊔ (p j).submodule) ⊓ ((p k).submodule ⊔ (p l).submodule) =
          φ (join (a i) (a j) ⊓ join (a k) (a l)) := by
      simp only [join, φ.map_inf, φ.map_sup, hspan]
    fin_cases i
    · exact hpair 0 1 3 4
    · exact hpair 1 2 4 5
    · exact hpair 2 3 5 0
  have hpos := generalPosition_in_chart p hp hline T a ha hspan
  refine ⟨?_, ?_⟩
  · intro i
    obtain ⟨hne, hrow⟩ :=
      opposite_side_rows_represent_meets u v x y z hu0 hu1 hv0 hv1 huv hpos i
    refine ⟨projectivity T (Projectivization.mk F _ hne), ?_⟩
    rw [submodule_projectivity, Projectivization.submodule_mk, hrow, hmeets]
  · rw [← opposite_side_meets_collinear_iff u v x y z hu0 hu1 hv0 hv1 huv hpos]
    simp only [pointSet_subset_iff]
    have hfin (L : Submodule F (Vec F)) : IsLine (φ L) ↔ IsLine L := by
      change Module.finrank F (L.map T.toLinearMap) = 2 ↔ Module.finrank F L = 2
      rw [T.finrank_map_eq]
    constructor
    · rintro ⟨L, hL, h⟩
      refine ⟨φ.symm L, (hfin _).1 (by rwa [φ.apply_symm_apply]), fun i => ?_⟩
      apply φ.le_iff_le.mp
      rw [φ.apply_symm_apply, ← hmeets]
      exact h i
    · rintro ⟨L, hL, h⟩
      refine ⟨φ L, (hfin _).2 hL, fun i => ?_⟩
      rw [hmeets]
      exact φ.monotone (h i)

private def parameterRepresentative (t : Option F) : Vec F :=
  t.elim ![0, 0, 1] (fun s => ![1, s, s ^ 2])

private theorem parametrization_submodule (t : Option F) :
    (parametrization (FrameSpec.linePoint t)).submodule =
      Submodule.span F {parameterRepresentative t} := by
  cases t with
  | none =>
    rw [show FrameSpec.linePoint (none : Option F) =
      Projectivization.mk F ![0, 1] (by
        intro h
        exact one_ne_zero (congrFun h (1 : Fin 2))) from rfl]
    rw [StandardConic.parametrization_mk, Projectivization.submodule_mk]
    congr 2
    funext i
    fin_cases i <;> simp [StandardConicSpec.quadraticCoordinates, parameterRepresentative]
  | some t =>
    rw [show FrameSpec.linePoint (some t) =
      Projectivization.mk F ![1, t] (by
        intro h
        exact one_ne_zero (congrFun h (0 : Fin 2))) from rfl]
    rw [StandardConic.parametrization_mk, Projectivization.submodule_mk]
    congr 2
    funext i
    fin_cases i <;> simp [StandardConicSpec.quadraticCoordinates, parameterRepresentative]

/-- Pascal's theorem and its converse for six points in general position. -/
theorem sixPointConic : PascalSixPointSpec.sixPointConic := by
  intro F _ h2 p hp hline
  let inc := Fin.castSuccEmb (n := 5)
  let p5 := p ∘ inc
  obtain ⟨E, hE, hvan, huniq⟩ := fivePointConic h2 p5 (fun i L hL =>
    hline (i.trans inc) L hL)
  obtain ⟨T, u, v, hu0, hu1, hv0, hv1, huv, hpar, hT⟩ :=
    parametersOnConic E h2 hE p5 (hp.comp inc.injective) hvan
  obtain ⟨r, hr⟩ := (projectivity_bijective T).surjective (p 5)
  let x := r.rep 0
  let y := r.rep 1
  let z := r.rep 2
  have hvec : (![x, y, z] : Vec F) = r.rep := by
    funext i
    fin_cases i <;> rfl
  let a := vertices u v x y z
  have ha (i) : a i ≠ 0 := by
    fin_cases i
    · intro h
      exact one_ne_zero (congrFun h (2 : Fin 3))
    · intro h
      exact one_ne_zero (congrFun h (0 : Fin 3))
    · intro h
      exact one_ne_zero (congrFun h (0 : Fin 3))
    · intro h
      exact one_ne_zero (congrFun h (0 : Fin 3))
    · intro h
      exact one_ne_zero (congrFun h (0 : Fin 3))
    · change (![x, y, z] : Vec F) ≠ 0
      rw [hvec]
      exact r.rep_nonzero
  have hfirst (i : Fin 5) :
      Projectivization.mk F (a (inc i)) (ha (inc i)) =
        parametrization (FrameSpec.linePoint (![none, some 0, some 1, some u, some v] i)) := by
    apply Projectivization.submodule_injective
    rw [Projectivization.submodule_mk, parametrization_submodule]
    congr 2
    fin_cases i <;> simp [a, vertices, parameterRepresentative, inc]
  have hlast : Projectivization.mk F (a 5) (ha 5) = r := by
    apply Projectivization.submodule_injective
    rw [Projectivization.submodule_mk, Projectivization.submodule_eq r]
    exact congrArg (fun w => Submodule.span F {w}) hvec
  have hpa (i : Fin 6) : projectivity T (Projectivization.mk F (a i) (ha i)) = p i := by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · exact (congrArg (projectivity T) hlast).trans hr
    · change projectivity T (Projectivization.mk F (a (inc j)) (ha (inc j))) = p5 j
      rw [hfirst, hpar]
  obtain ⟨hpoints, hcriterion⟩ :=
    criterionInChart p hp hline T u v x y z hu0 hu1 hv0 hv1 huv ha hpa
  have hE5 : p 5 ∈ projectiveLocus E ↔ x * z = y ^ 2 := by
    rw [← hpa 5, hT, StandardConic.mem_standardLocus_mk]
    exact sub_eq_zero
  have hExtend (h : p 5 ∈ projectiveLocus E) (i : Fin 6) : p i ∈ projectiveLocus E :=
    Fin.lastCases h hvan i
  have hRestrict (E' : ProjectiveEquation F (Fin 3)) (h : ∀ i, p i ∈ projectiveLocus E') :
      E' = E := huniq E' (fun i => h (inc i))
  refine ⟨hpoints, ?_, ?_⟩
  · rw [hcriterion, ← hE5]
    constructor
    · exact fun h => ⟨E, hExtend h⟩
    · rintro ⟨E', h⟩
      simpa only [hRestrict E' h] using h 5
  · intro E' h
    rw [hRestrict E' h]
    exact ⟨hE, hRestrict⟩

end JointGeometry.Pascal
