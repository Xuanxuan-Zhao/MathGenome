import Mathlib.FieldTheory.RatFunc.AsPolynomial
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Fundamental
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.LiftResidue
import Mathlib.Algebra.Polynomial.Lifts

noncomputable section
namespace JointFoundations.FND03.Valued
open Polynomial IntermediateField
open private eval_field lift_split from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.HenselUnique
universe u v w
variable {E : Type u} [Field E] {K : Type v} [Field K] [Algebra E K]
  {A : ValuationSubring E} {B : ValuationSubring K}
local notation "ρ" => IsLocalRing.residue
open private restrict_extension from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Conjugacy
set_option linter.style.haveILetI false
set_option maxHeartbeats 800000

private theorem degree_bounds {e f n d : ℕ} (he : e ≠ 0) (hd : 0 < d)
    (h : e * f ≤ n) (hu : n ≤ d) (hl : d ≤ f) :
    n = d ∧ e = 1 ∧ f = n := by
  have hf := Nat.le_mul_of_pos_left f (Nat.pos_of_ne_zero he)
  have := le_of_mul_le_mul_right (show e * f ≤ 1 * f by omega) (show 0 < f by omega)
  omega

private theorem reduction (h : IsValuedEmbedding A B (algebraMap E K)) (p : A[X]) :
    (p.map (integralMap h)).map (ρ B) = (p.map (ρ A)).map (residueMap h) := by
  rw [Polynomial.map_map, Polynomial.map_map]
  exact congrArg (fun f : A →+* Residue B => p.map f)
    (RingHom.ext fun c => (IsLocalRing.ResidueField.map_residue (integralMap h) c).symm)

theorem minimal_lift_degree : Laws.minimal_lift_degree.{u,v} := by
  intro E _ K _ _ A B h x p
  letI := (residueMap h).toAlgebra
  intro hp hred hx
  let M := E⟮(x : K)⟯
  let D := B.comap M.val.toRingHom
  let a := ρ B x
  have hi : IsValuedEmbedding A D (algebraMap E M) := restrict_extension h M
  have hj : IsValuedEmbedding D B M.val.toRingHom := extends_iff_comap.mpr rfl
  letI := (residueMap hi).toAlgebra
  let f : Residue D →ₐ[Residue A] Residue B :=
    { residueMap hj with
      commutes' := fun z => DFunLike.congr_fun (side_comp hi hj h).2.symm z }
  have he : a ∈ f.fieldRange := by
    let y : D := ⟨AdjoinSimple.gen E (x : K), x.property⟩
    exact ⟨ρ D y, IsLocalRing.ResidueField.map_residue (integralMap hj) y⟩
  have le : (Residue A)⟮a⟯ ≤ f.fieldRange := adjoin_simple_le_iff.mpr he
  have ha : IsIntegral (Residue A) a := by
    by_contra hn
    exact (hp.map (ρ A)).ne_zero (hred.trans (minpoly.eq_zero hn))
  have ev : aeval (x : K) (p.map A.subtype) = 0 := by
    rw [← eval_field h p x, hx, map_zero]
  have ix : IsIntegral E (x : K) := ⟨_, hp.map A.subtype, ev⟩
  haveI : FiniteDimensional E M := adjoin.finiteDimensional ix
  have up : Module.finrank E M ≤ (minpoly (Residue A) a).natDegree := by
    change Module.finrank E E⟮(x : K)⟯ ≤ (minpoly (Residue A) (ρ B x)).natDegree
    rw [adjoin.finrank ix, ← hred, hp.natDegree_map]
    exact (natDegree_le_natDegree (minpoly.min E _ (hp.map A.subtype) ev)).trans
      natDegree_map_le
  obtain ⟨hi0,hfin,hineq⟩ := fundamental_inequality hi inferInstance
  haveI : FiniteDimensional (Residue A) (Residue D) := hfin
  haveI : FiniteDimensional (Residue A) f.fieldRange :=
    Module.Finite.equiv f.equivFieldRange.toLinearEquiv
  have hfr : residueDegree hi = Module.finrank (Residue A) f.fieldRange :=
    f.equivFieldRange.toLinearEquiv.finrank_eq
  have lo : (minpoly (Residue A) a).natDegree ≤ residueDegree hi := by
    rw [← adjoin.finrank ha, hfr]
    exact LinearMap.finrank_le_finrank_of_injective (f := (inclusion le).toLinearMap)
      (inclusion le).injective
  obtain ⟨hn,hr,hf⟩ := degree_bounds hi0.index_ne_zero (minpoly.natDegree_pos ha) hineq up lo
  refine ⟨inferInstance, hn, hi, hr, hf, hj, ?_⟩
  have eq := eq_of_le_of_finrank_le le (by rw [← hfr, hf, hn, adjoin.finrank ha])
  exact congrArg (fun T : IntermediateField (Residue A) (Residue B) => (T : Set (Residue B))) eq.symm

private theorem lift_poly {A : ValuationSubring E} {q : (Residue A)[X]} (hq : q.Monic) :
    ∃ p : A[X], p.map (ρ A) = q ∧ p.Monic := by
  obtain ⟨p,e,_,m⟩ := lifts_and_natDegree_eq_and_monic
    (mem_lifts_of_surjective (IsLocalRing.residue_surjective (R := A)) q) hq
  exact ⟨p,e,m⟩

private theorem lift_eq (h : IsValuedEmbedding A B (algebraMap E K)) (a : Residue B)
    (p : A[X]) :
    (p.map (integralMap h) |>.map (ρ B)).eval a =
      (p.map (ρ A)).eval₂ (residueMap h) a := by rw [reduction, eval_map]

theorem lift_minimal_residue : Laws.lift_minimal_residue.{u,v} := by
  intro E _ K _ _ A B h a
  letI := (residueMap h).toAlgebra
  intro hb hs
  obtain ⟨p,e,m⟩ := lift_poly (minpoly.monic hs.isIntegral)
  have hr : ((p.map (integralMap h)).map (ρ B)).eval a = 0 := by
    rw [lift_eq, e]
    exact minpoly.aeval _ _
  have hd : (derivative ((p.map (integralMap h)).map (ρ B))).eval a ≠ 0 := by
    rw [reduction, e, derivative_map, eval_map]
    exact Polynomial.Separable.aeval_derivative_ne_zero hs (minpoly.aeval _ _)
  obtain ⟨x,hx,he⟩ := hb _ _ hr hd
  exact ⟨p,m,e,x,hx,he,minimal_lift_degree h x p m (by rw [hx]; exact e) he⟩

theorem residue_algClosed [IsAlgClosed K] (B : ValuationSubring K) : IsAlgClosed (Residue B) := by
  apply IsAlgClosed.of_exists_root
  intro q hq hi
  obtain ⟨p,e,m⟩ := lift_poly hq
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_root (p.map B.subtype) (by
    apply ne_of_gt
    rw [← natDegree_pos_iff_degree_pos, m.natDegree_map, ← m.natDegree_map (ρ B), e]
    exact hi.natDegree_pos)
  have ix : IsIntegral B x := ⟨p,m,by rw [← eval_map]; exact hx⟩
  obtain ⟨y,rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp ix
  have hy : p.eval y = 0 := by
    apply B.subtype_injective
    rw [map_zero, ← eval₂_at_apply, ← eval_map]
    exact hx
  exact ⟨ρ B y, by rw [← e, eval_map, eval₂_at_apply, hy, map_zero]⟩

theorem realize_unramified : Laws.realize_unramified.{u,v,w} := by
  intro E _ K _ _ _ A B h R _ _ _ _
  letI := (residueMap h).toAlgebra
  have : IsAlgClosed K := IsAlgClosure.isAlgClosed (R := E)
  haveI := residue_algClosed B
  let f : R →ₐ[Residue A] Residue B := IsAlgClosed.lift
  obtain ⟨z,hz⟩ := Field.exists_primitive_element (Residue A) R
  have hs : IsSeparable (Residue A) (f z) := by
    unfold IsSeparable
    rw [minpoly.algHom_eq f f.injective]
    exact Algebra.IsSeparable.isSeparable _ _
  have hb : Henselian B := by
    intro p a h0 hd
    apply lift_split p (IsAlgClosed.splits _) _ a h0
    intro he
    simp [he] at hd
  obtain ⟨_,_,_,x,hx,_,hu⟩ := lift_minimal_residue h (f z) hb hs
  refine ⟨f,x,hu,?_⟩
  rw [hx, ← Set.image_singleton, ← adjoin_map, hz]
  ext a
  change (∃ b, b ∈ (⊤ : IntermediateField (Residue A) R) ∧ f b = a) ↔ ∃ b, f b = a
  simp

private theorem lift_inside (h : IsValuedEmbedding A B (algebraMap E K))
    (ha : Henselian A) (z : B) (iz : IsIntegral E (z : K)) (p : A[X])
    (hr : ((p.map (integralMap h)).map (ρ B)).eval (ρ B z) = 0)
    (hd : (derivative ((p.map (integralMap h)).map (ρ B))).eval (ρ B z) ≠ 0) :
    ∃ y : B, (y : K) ∈ E⟮(z : K)⟯ ∧ ρ B y = ρ B z ∧ (p.map (integralMap h)).eval y = 0 := by
  let M := E⟮(z : K)⟯
  let D := B.comap M.val.toRingHom
  haveI : FiniteDimensional E M := adjoin.finiteDimensional iz
  have i : IsValuedEmbedding A D (algebraMap E M) := restrict_extension h M
  have j : IsValuedEmbedding D B M.val.toRingHom := extends_iff_comap.mpr rfl
  let t : D := ⟨AdjoinSimple.gen E (z : K), z.property⟩
  let q := p.map (integralMap i)
  have eq : q.map (integralMap j) = p.map (integralMap h) := by
    unfold q
    rw [Polynomial.map_map]
    rfl
  have ez : integralMap j t = z := rfl
  rw [← eq, derivative_map, eval_map, eval₂_at_apply, derivative_map, ← ez, eval_map, eval₂_at_apply] at hd
  rw [← eq, eval_map, eval₂_at_apply, ← ez, eval_map, eval₂_at_apply] at hr
  have ht : (q.map (ρ D)).eval (ρ D t) = 0 := by
    apply (residueMap j).injective
    rw [map_zero, eval_map, eval₂_at_apply]
    exact hr
  have dt : (derivative (q.map (ρ D))).eval (ρ D t) ≠ 0 := by
    rw [derivative_map, eval_map, eval₂_at_apply]
    exact fun e => hd (show residueMap j (ρ D ((derivative q).eval t)) = 0 by rw [e,map_zero])
  obtain ⟨y,hy,ey⟩ := henselian_algebraic ha i _ _ ht dt
  refine ⟨integralMap j y, y.val.property, ?_, ?_⟩
  · exact congrArg (residueMap j) hy
  · rw [← eq, eval_map, eval₂_at_apply, ey, map_zero]

private theorem reduced_root (p : B[X]) (z : B) (hz : p.eval z = 0) :
    (p.map (ρ B)).eval (ρ B z) = 0 := by rw [eval_map, eval₂_at_apply, hz, map_zero]

theorem simple_lift_base_change : Laws.simple_lift_base_change.{u,v} := by
  intro E _ K _ _ A B h x p
  letI := (residueMap h).toAlgebra
  intro a ha hp hx hd
  have hr := reduced_root _ x hx
  have er : aeval a (p.map (ρ A)) = 0 := by rw [lift_eq] at hr; exact hr
  have ia : IsIntegral (Residue A) a := ⟨_,hp.map (ρ A),er⟩
  have hs : IsSeparable (Residue A) a := by
    apply (separable_iff_derivative_ne_zero (minpoly.irreducible ia)).mpr
    intro e
    obtain ⟨r,he⟩ := minpoly.dvd _ _ er
    apply hd
    rw [reduction, derivative_map, eval_map]
    change aeval a (derivative (p.map (ρ A))) = 0
    rw [he, derivative_mul,e,zero_mul,zero_add,map_mul,minpoly.aeval,zero_mul]
  obtain ⟨q,eq,m⟩ := lift_poly (minpoly.monic ia)
  have ix : IsIntegral E (x : K) := ⟨_,hp.map A.subtype,show aeval (x : K) _ = 0 by
    rw [← eval_field h p x, hx, map_zero]⟩
  obtain ⟨y,ym,hy,ey⟩ := lift_inside h ha x ix q
    (by rw [lift_eq,eq]; exact minpoly.aeval _ _)
    (by rw [reduction,eq,derivative_map,eval_map]
        exact Polynomial.Separable.aeval_derivative_ne_zero hs (minpoly.aeval _ _))
  have iy : IsIntegral E (y : K) := ⟨_,m.map A.subtype,show aeval (y : K) _ = 0 by
    rw [← eval_field h q y, ey, map_zero]⟩
  obtain ⟨z,zm,hz,ez⟩ := lift_inside h ha y iy p (by rw [hy]; exact hr) (by rw [hy]; exact hd)
  have ex : x = z := simple_lift_unique _ hx ez (hz.trans hy).symm hd
  have same : E⟮(x : K)⟯ = E⟮(y : K)⟯ :=
    le_antisymm (adjoin_simple_le_iff.mpr (by rw [ex]; exact zm)) (adjoin_simple_le_iff.mpr ym)
  refine ⟨?_,q,m,eq,y,hy,ey,same⟩
  have hu := minimal_lift_degree h y q m (by rw [hy]; exact eq) ey
  let P := fun (M : IntermediateField E K) (b : Residue B) =>
    let D := B.comap M.val.toRingHom
    FiniteDimensional E M ∧ Module.finrank E M = (minpoly (Residue A) b).natDegree ∧
      ∃ i : IsValuedEmbedding A D (algebraMap E M),
      ramificationIndex i = 1 ∧ residueDegree i = Module.finrank E M ∧
      ∃ j : IsValuedEmbedding D B M.val.toRingHom,
        Set.range (residueMap j) = (↑((Residue A)⟮b⟯) : Set (Residue B))
  change P E⟮(x : K)⟯ (ρ B x)
  rw [same, ← hy]
  exact hu

private theorem normalize_poly (A : ValuationSubring E) {p : E[X]} (hp : p ≠ 0) :
    ∃ (c : E) (q : A[X]), c ≠ 0 ∧ p = C c * q.map A.subtype ∧
      q.map (ρ A) ≠ 0 ∧ (q.map (ρ A)).degree ≤ p.degree := by
  classical
  obtain ⟨n,hn,hm⟩ := Finset.exists_max_image p.support (fun i => A.valuation (p.coeff i))
    (support_nonempty.mpr hp)
  let c := p.coeff n
  have hc : c ≠ 0 := mem_support_iff.mp hn
  have mem : C c⁻¹ * p ∈ lifts A.subtype := by
    apply (lifts_iff_coeff_lifts _).mpr
    intro i
    rw [coeff_C_mul]
    refine ⟨⟨_,?_⟩,rfl⟩
    change c⁻¹ * p.coeff i ∈ A
    rw [← A.valuation_le_one_iff, map_mul, map_inv₀,
      inv_mul_le_iff₀ (A.valuation.pos_iff.mpr hc), mul_one]
    by_cases hi : i ∈ p.support
    · exact hm i hi
    · rw [notMem_support_iff.mp hi, map_zero]
      exact zero_le
  obtain ⟨q,hq⟩ := (lifts_iff_set_range _).mp mem
  refine ⟨c,q,hc,by rw [hq, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hc, map_one, one_mul],?_,?_⟩
  · have h1 : q.coeff n = 1 := by
      apply A.subtype_injective
      rw [← coeff_map,hq,coeff_C_mul,map_one]
      exact inv_mul_cancel₀ hc
    intro he
    have := congrArg (fun r : (Residue A)[X] => r.coeff n) he
    simp [coeff_map,h1] at this
  · apply degree_map_le.trans
    rw [← degree_map_eq_of_injective A.subtype_injective, hq, degree_C_mul (inv_ne_zero hc)]

section Match
variable {L : Type w} [Field L] [Algebra E L] {D : ValuationSubring L}
    (h : IsValuedEmbedding A B (algebraMap E K))
    (k : IsValuedEmbedding A D (algebraMap E L))
    (r : Residue B →+* Residue D)

private def Matched (E : Type*) [Field E] [Algebra E K] [Algebra E L]
    (r : Residue B →+* Residue D) (x : K) (y : L) : Prop :=
  ∃ (c : E) (s : Bˣ) (t : Dˣ), c ≠ 0 ∧
    x = algebraMap E K c * (s : K) ∧ y = algebraMap E L c * (t : L) ∧
    r (ρ B (s : B)) = ρ D (t : D)

private theorem matched_ne {x : K} {y : L} (m : Matched E r x y) : x ≠ 0 ∧ y ≠ 0 := by
  obtain ⟨c,s,t,hc,rfl,rfl,_⟩ := m
  exact ⟨mul_ne_zero ((_root_.map_ne_zero _).mpr hc) (s.isUnit.map B.subtype).ne_zero,
    mul_ne_zero ((_root_.map_ne_zero _).mpr hc) (t.isUnit.map D.subtype).ne_zero⟩

private theorem transport_eval
    (hr : r.comp (residueMap h) = residueMap k) (q : A[X]) (a : Residue B) :
    ((q.map (integralMap k)).map (ρ D)).eval (r a) =
      r (((q.map (integralMap h)).map (ρ B)).eval a) := by
  rw [reduction,reduction, ← hr, ← Polynomial.map_map,eval_map,eval₂_at_apply]

private theorem matched_poly (hr : r.comp (residueMap h) = residueMap k)
    (x : B) (y : D) (hy : ρ D y = r (ρ B x)) (p : E[X]) (hp : p ≠ 0)
    (hn : ∀ q : (Residue A)[X], q ≠ 0 → q.degree ≤ p.degree →
      q.eval₂ (residueMap h) (ρ B x) ≠ 0) :
    Matched E r (aeval (x : K) p) (aeval (y : L) p) := by
  obtain ⟨c,q,hc,eq,ne,le⟩ := normalize_poly A hp
  have he : ρ D ((q.map (integralMap k)).eval y) =
      r (ρ B ((q.map (integralMap h)).eval x)) := by
    rw [← eval₂_at_apply, ← eval_map, hy, transport_eval h k r hr, eval_map, eval₂_at_apply]
  have hs : ρ B ((q.map (integralMap h)).eval x) ≠ 0 := by
    rw [← eval₂_at_apply, ← eval_map, lift_eq]
    exact hn _ ne le
  have ht := (IsLocalRing.residue_ne_zero_iff_isUnit _).mp
    (show ρ D ((q.map (integralMap k)).eval y) ≠ 0 by rw [he]; exact (_root_.map_ne_zero r).mpr hs)
  have hu := (IsLocalRing.residue_ne_zero_iff_isUnit _).mp hs
  refine ⟨c,hu.unit,ht.unit,hc,?_,?_,he.symm⟩
  · rw [eq,map_mul,aeval_C,← eval_field h q x]; rfl
  · rw [eq,map_mul,aeval_C,← eval_field k q y]; rfl

private theorem matched_div {x x' : K} {y y' : L}
    (m : Matched E r x y) (n : Matched E r x' y') :
    Matched E r (x / x') (y / y') := by
  obtain ⟨c,s,t,hc,rfl,rfl,hs⟩ := m
  obtain ⟨d,u,v,hd,rfl,rfl,hu⟩ := n
  refine ⟨c/d,s/u,t/v,div_ne_zero hc hd,?_,?_,?_⟩
  · rw [map_div₀,mul_div_mul_comm]
    change _ = _ * B.subtype ((s/u : Bˣ) : B)
    simp only [div_eq_mul_inv, Units.val_mul,map_mul,map_units_inv]; rfl
  · rw [map_div₀,mul_div_mul_comm]
    change _ = _ * D.subtype ((t/v : Dˣ) : D)
    simp only [div_eq_mul_inv, Units.val_mul,map_mul,map_units_inv]; rfl
  · simp only [div_eq_mul_inv, Units.val_mul, map_mul, map_units_inv, map_inv₀,hs,hu]


private theorem matched_field (x : B) (y : D) (F : E⟮(x : K)⟯ →ₐ[E] L)
    (hF : F (AdjoinSimple.gen E (x : K)) = (y : L))
    (hm : ∀ p : E[X], aeval (x : K) p ≠ 0 →
      Matched E r (aeval (x : K) p) (aeval (y : L) p)) :
    ∀ z : E⟮(x : K)⟯, z.val ≠ 0 → Matched E r z.val (F z) := by
  intro z hz
  obtain ⟨p,q,e⟩ := (mem_adjoin_simple_iff E z.val).mp z.property
  have hp : aeval (x : K) p ≠ 0 := fun he => hz (by rw [e,he,zero_div])
  have hq : aeval (x : K) q ≠ 0 := fun he => hz (by rw [e,he,div_zero])
  let t := AdjoinSimple.gen E (x : K)
  have eg : z = aeval t p / aeval t q := by
    apply (E⟮(x : K)⟯).val.injective
    rw [map_div₀]
    change z.val = (E⟮(x : K)⟯).val (aeval t p) / (E⟮(x : K)⟯).val (aeval t q)
    rw [← aeval_algHom_apply, ← aeval_algHom_apply]
    exact e
  have ef : F z = aeval (y : L) p / aeval (y : L) q := by
    rw [eg,map_div₀, ← aeval_algHom_apply, ← aeval_algHom_apply,hF]
  rw [ef,e]
  exact matched_div r (hm p hp) (hm q hq)

private theorem trans_of_eval_ne {R : Type*} [Field R] [Algebra E R] (x : R)
    (h : ∀ p : E[X], p ≠ 0 → aeval x p ≠ 0) : Transcendental E x := by
  rintro ⟨p,hp,he⟩
  exact h p hp he

private theorem match_extension (hr : r.comp (residueMap h) = residueMap k)
    (hb : Henselian B) (hd : Henselian D) (a : Residue B)
    (ha : letI := (residueMap h).toAlgebra
          Transcendental (Residue A) a ∨ IsSeparable (Residue A) a) :
    ∃ x : B, ρ B x = a ∧ ∃ F : E⟮(x : K)⟯ →ₐ[E] L,
      ∀ z, z.val ≠ 0 → Matched E r z.val (F z) := by
  letI := (residueMap h).toAlgebra
  rcases ha with ht | hs
  · obtain ⟨x,hx⟩ := IsLocalRing.residue_surjective a
    obtain ⟨y,hy⟩ := IsLocalRing.residue_surjective (r a)
    have hm (p : E[X]) (hp : p ≠ 0) :=
      matched_poly h k r hr x y (hy.trans (congrArg r hx.symm)) p hp (by
        intro q hq _ e
        rw [hx] at e
        exact hq ((transcendental_iff_injective.mp ht) (e.trans (map_zero _).symm)))
    have tx := trans_of_eval_ne (E := E) (x : K) fun p hp => (matched_ne r (hm p hp)).1
    have ty := trans_of_eval_ne (E := E) (y : L) fun p hp => (matched_ne r (hm p hp)).2
    let F := (E⟮(y : L)⟯).val.comp ((RatFunc.algEquivOfTranscendental _ tx).symm.trans
      (RatFunc.algEquivOfTranscendental _ ty)).toAlgHom
    refine ⟨x,hx,F,matched_field r x y F ?_ ?_⟩
    · simp [F,RatFunc.algEquivOfTranscendental_symm_gen,RatFunc.algEquivOfTranscendental_X]
    · intro p hp
      exact hm p fun e => hp (by rw [e,map_zero])
  obtain ⟨p,m,eq,x,hx,ex,hu⟩ := lift_minimal_residue h a hb hs
  have hr0 := reduced_root _ x ex
  rw [hx] at hr0
  have hy0 : ((p.map (integralMap k)).map (ρ D)).eval (r a) = 0 := by
    rw [transport_eval h k r hr,hr0,map_zero]
  have hyd : (derivative ((p.map (integralMap k)).map (ρ D))).eval (r a) ≠ 0 := by
    rw [reduction, ← hr, ← Polynomial.map_map,derivative_map,eval_map,eval₂_at_apply,
      eq,derivative_map,eval_map]
    exact (_root_.map_ne_zero r).mpr
      (Polynomial.Separable.aeval_derivative_ne_zero hs (minpoly.aeval _ _))
  obtain ⟨y,hy,ey⟩ := hd _ _ hy0 hyd
  have rx : aeval (x : K) (p.map A.subtype) = 0 := by rw [← eval_field h p x,ex,map_zero]
  have ry : aeval (y : L) (p.map A.subtype) = 0 := by rw [← eval_field k p y,ey,map_zero]
  have ix : IsIntegral E (x : K) := ⟨_,m.map A.subtype,rx⟩
  have em : p.map A.subtype = minpoly E (x : K) := by
    apply eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic ix) (m.map _) (minpoly.dvd _ _ rx)
    rw [← adjoin.finrank ix,hu.2.1,hx,← eq,m.natDegree_map,m.natDegree_map]
  have ry' : aeval (y : L) (minpoly E (x : K)) = 0 := by rw [← em,ry]
  let F := (AdjoinRoot.liftAlgHom _ (Algebra.ofId E L) (y : L) ry').comp
    (adjoinRootEquivAdjoin E ix).symm.toAlgHom
  refine ⟨x,hx,F,matched_field r x y F ?_ ?_⟩
  · simp [F,adjoinRootEquivAdjoin_symm_apply_gen]
    exact AdjoinRoot.liftAlgHom_root _ (Algebra.ofId E L) (y : L) ry'
  intro q hq
  rw [← aeval_modByMonic_eq_self_of_root rx, ← aeval_modByMonic_eq_self_of_root ry]
  apply matched_poly h k r hr x y (by rw [hy,hx])
  · intro e
    apply hq
    rw [← aeval_modByMonic_eq_self_of_root rx,e,map_zero]
  intro s ne le he
  rw [hx] at he
  have lt := le.trans_lt (degree_modByMonic_lt q (m.map A.subtype))
  rw [m.degree_map, ← m.degree_map (ρ A), eq] at lt
  exact lt.not_ge (degree_le_of_dvd (minpoly.dvd (Residue A) a (p := s) he) ne)
end Match

private theorem residue_mul_unit (B : ValuationSubring K) (x : K) (s : Bˣ) :
    residue B (x * (s : K)) = residue B x * ρ B (s : B) := by
  by_cases hx : x ∈ B
  · exact ((residue_arithmetic B).2.2 ⟨x,hx⟩ s).2.1.trans
      (congrArg (residue B x * ·) (residue_integral B s))
  have hn : x * (s : K) ∉ B := by
    rw [mem_iff_value_nonneg, value_mul, (isUnit_iff_value_zero B s).mp s.isUnit,
      add_zero, ← mem_iff_value_nonneg]
    exact hx
  rw [residue_nonintegral B _ hn,residue_nonintegral B _ hx,zero_mul]

theorem extend_residue_embedding : Laws.extend_residue_embedding.{u,v,w} := by
  intro E _ K _ _ L _ A B D h f k r g
  letI := f.toAlgebra
  letI := (residueMap h).toAlgebra
  intro hb hd hg hv hr a ha
  have comm : r.comp (residueMap h) = residueMap k := by
    ext b
    obtain ⟨z,rfl⟩ := residue_surj A b
    rw [RingHom.comp_apply,residueMap_residue,residueMap_residue,hr]
  obtain ⟨x,hx,F,hm⟩ := match_extension (L := L) h k r comm hb hd a ha
  let M := E⟮(x : K)⟯
  have val (z : M) : WithTop.map g (value B z.val) = value D (F z) := by
    by_cases hz : z = 0
    · simp [hz]
    obtain ⟨c,s,t,hc,es,et,_⟩ := hm z (fun e => hz (Subtype.ext e))
    rw [es,et,value_mul,value_mul,(isUnit_iff_value_zero B s).mp s.isUnit,
      (isUnit_iff_value_zero D t).mp t.isUnit,add_zero,add_zero]
    exact hv c
  refine ⟨x,hx,F.toRingHom,F.commutes,val,?_,?_,?_⟩
  · intro z
    by_cases hz : z = 0
    · simp [hz,(residue_arithmetic B).1,(residue_arithmetic D).1]
    obtain ⟨c,s,t,hc,es,et,eq⟩ := hm z (fun e => hz (Subtype.ext e))
    change r (residue B z.val) = residue D (F z)
    rw [es,et,residue_mul_unit,residue_mul_unit,map_mul,eq,hr]
    rfl
  · have j : IsValuedEmbedding (B.comap M.val.toRingHom) B M.val.toRingHom :=
      extends_iff_comap.mpr rfl
    intro z w
    refine (j z w).trans ?_
    change B.valuation w.val ≤ B.valuation z.val ↔ D.valuation (F w) ≤ D.valuation (F z)
    rw [← value_le_iff,← value_le_iff,← val,← val,hg.withTop_map.le_iff_le]
  · intro b d hB hD he z
    by_cases hz : z = 0
    · simp [hz,hB.2.2,hD.2.2]
    obtain ⟨c,s,t,hc,es,et,eq⟩ := hm z (fun e => hz (Subtype.ext e))
    change r (b z.val) = d (F z)
    rw [es,et,hB.1 (algebraMap E K c) (s : K) ((_root_.map_ne_zero _).mpr hc) (s.isUnit.map B.subtype).ne_zero,
      hD.1 (algebraMap E L c) (t : L) ((_root_.map_ne_zero _).mpr hc) (t.isUnit.map D.subtype).ne_zero,
      hB.2.1,hD.2.1,map_mul,he,eq]
    rfl
end JointFoundations.FND03.Valued
