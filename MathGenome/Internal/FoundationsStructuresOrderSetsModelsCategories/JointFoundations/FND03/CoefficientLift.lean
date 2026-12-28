import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.CoefficientLift
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Coordinates
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Gauss
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.LiftResidue
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Henselization
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental

noncomputable section
namespace JointFoundations.FND03.Valued
open IntermediateField Polynomial
open private lift_poly lift_eq from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.LiftResidue
open private lift_split from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.HenselUnique
universe u v
variable {E : Type u} [Field E] {F : Type v} [Field F]
  {A : ValuationSubring E} {B : ValuationSubring F}
local notation "ρ" => IsLocalRing.residue
set_option maxHeartbeats 900000
set_option linter.style.haveILetI false

private def Powers (A : ValuationSubring E) (p : ℕ) (D : Subfield E) : Prop :=
  ∀ x ∈ D, x ≠ 0 → ∃ n : ℤ, A.valuation x = A.valuation ((p : E) ^ n)

private lemma prime_nat (A : ValuationSubring E) (p : ℕ) (hp : p.Prime)
    [CharP (Residue A) p] (n : ℕ) (hn : (n : E) ≠ 0) :
    ∃ k : ℕ, A.valuation (n : E) = A.valuation ((p : E) ^ k) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hd : p ∣ n
    · obtain ⟨m,rfl⟩ := hd
      rw [Nat.cast_mul] at hn ⊢
      have hm := right_ne_zero_of_mul hn
      have hpos : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; simp at hm)
      obtain ⟨k,hk⟩ := ih m (by simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt hpos) hm
      exact ⟨k+1, by rw [pow_succ', map_mul, map_mul, hk]⟩
    · have hu : IsUnit (n : A) := (IsLocalRing.residue_ne_zero_iff_isUnit _).mp (by
        rw [map_natCast, ne_eq, CharP.cast_eq_zero_iff _ p]
        exact hd)
      refine ⟨0, ?_⟩
      rw [pow_zero, map_one]
      simpa using (A.valuation_eq_one_iff _).mp hu

private lemma prime_powers (A : ValuationSubring E) (p : ℕ) (hp : p.Prime)
    [CharP (Residue A) p] : Powers A p ⊥ := by
  have hi (n : ℤ) (hn : (n : E) ≠ 0) :
      ∃ k : ℕ, A.valuation (n : E) = A.valuation ((p : E) ^ k) := by
    cases n with
    | ofNat n => simp only [Int.ofNat_eq_natCast, Int.cast_natCast] at hn ⊢; exact prime_nat A p hp n hn
    | negSucc n =>
      rw [Int.cast_negSucc, A.valuation.map_neg]
      rw [Int.cast_negSucc, neg_ne_zero] at hn
      exact prime_nat A p hp _ hn
  intro x hx hn
  rw [← Subfield.closure_empty, Subfield.mem_closure_iff, Subring.closure_empty] at hx
  obtain ⟨a,ha,b,hb,rfl⟩ := hx
  obtain ⟨r,rfl⟩ := Subring.mem_bot.mp ha
  obtain ⟨s,rfl⟩ := Subring.mem_bot.mp hb
  have hr : (r : E) ≠ 0 := by intro e; simp [e] at hn
  have hs : (s : E) ≠ 0 := by intro e; simp [e] at hn
  obtain ⟨k,hk⟩ := hi r hr
  obtain ⟨l,hl⟩ := hi s hs
  by_cases h : (p : E) = 0
  · have aux (m : ℕ) (a : E) (ha : a ≠ 0)
        (e : A.valuation a = A.valuation ((p : E) ^ m)) : A.valuation a = 1 := by
      cases m with
      | zero => simpa using e
      | succ m => simp [h, ha] at e
    exact ⟨0, by rw [map_div₀, aux k _ hr hk, aux l _ hs hl]; simp⟩
  exact ⟨(k : ℤ) - l, by rw [zpow_sub₀ h, zpow_natCast, zpow_natCast, map_div₀, map_div₀, hk, hl]⟩

section
variable [Algebra E F] (h : IsValuedEmbedding A B (algebraMap E F))

private lemma image_res (M : IntermediateField E F) :
    residue B '' (M : Set F) = Set.range (residueMap (Gauss.incl B M)) := by
  ext a
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨_, residueMap_residue (Gauss.incl B M) (⟨x,hx⟩ : M)⟩
  · rintro ⟨r,rfl⟩
    obtain ⟨x,rfl⟩ := residue_surj _ r
    exact ⟨x,x.property,(residueMap_residue (Gauss.incl B M) x).symm⟩

omit [Algebra E F] in
private lemma val_eq {f : E →+* F} (i : IsValuedEmbedding A B f) {x y : E}
    (e : A.valuation x = A.valuation y) : B.valuation (f x) = B.valuation (f y) :=
  le_antisymm ((i y x).mp e.le) ((i x y).mp e.ge)

private lemma in_range {z : Fˣ} (hz : finiteValue B z ∈ (valueHom h).range) :
    ∃ x : Eˣ, B.valuation z = B.valuation (algebraMap E F x) := by
  obtain ⟨g,hg⟩ := hz
  obtain ⟨x,rfl⟩ := finiteValue_surjective A g
  change valueMap h _ = _ at hg
  rw [valueMap_finiteValue] at hg
  exact ⟨x,congrArg (fun g : Gamma B => ((OrderDual.ofDual g).toMul : B.ValueGroup)) hg.symm⟩

private lemma unram_powers {p : ℕ}
    (he : ∀ x : Eˣ, ∃ n : ℤ, B.valuation (algebraMap E F x) = B.valuation ((p : F)^n))
    {x : B} (hu : UnramifiedGenerator h x) : Powers B p E⟮(x : F)⟯.toSubfield := by
  obtain ⟨_,_,i,hi,_⟩ := hu
  intro y hy hn
  let M := E⟮(x : F)⟯
  let z := Units.mk0 (⟨y,hy⟩ : M) (by exact fun e => hn (congrArg Subtype.val e))
  have ht := AddSubgroup.index_eq_one.mp hi
  obtain ⟨a,ha⟩ := in_range i (z := z) (by rw [ht]; trivial)
  obtain ⟨n,en⟩ := he a
  exact ⟨n,(val_eq (Gauss.incl B M) ha).trans en⟩

private lemma gauss_one {p : ℕ}
    (he : ∀ x : Eˣ, ∃ n : ℤ, B.valuation (algebraMap E F x) = B.valuation ((p : F)^n))
    (t : F) :
    letI := (residueMap h).toAlgebra
    Transcendental (Residue A) (residue B t) →
    Powers B p E⟮t⟯.toSubfield ∧
    residue B '' (E⟮t⟯ : Set F) = ((Residue A)⟮residue B t⟯ : Set (Residue B)) := by
  letI := (residueMap h).toAlgebra
  intro ht
  let x : Empty → Fˣ := Empty.elim
  let y : Unit → F := fun _ => t
  have hi : Gauss.Independent h x y :=
    ⟨linearIndependent_empty_type, algebraicIndependent_unique_type_iff.mpr ht⟩
  obtain ⟨g,r⟩ := Gauss.sides h x y hi
  have e : Set.range (Gauss.family x y) = {t} := by
    ext a
    constructor
    · rintro ⟨i,rfl⟩
      cases i with
      | inl i => exact i.elim
      | inr i => rfl
    · rintro rfl
      exact ⟨Sum.inr (), rfl⟩
  rw [e] at g r
  refine ⟨?_,by simpa [y,Function.comp_def] using r⟩
  intro a ha hn
  let z := Units.mk0 a hn
  have hz := (g (finiteValue B z)).mp ⟨z,ha,rfl⟩
  simp only [Set.range_eq_empty, AddSubgroup.closure_empty, sup_bot_eq] at hz
  obtain ⟨b,hb⟩ := in_range h hz
  obtain ⟨n,en⟩ := he b
  exact ⟨n,hb.trans en⟩
end

private lemma coeff_base [IsAlgClosed E] (A : ValuationSubring E) (p : ℕ) (hp : p.Prime)
    [CharP (Residue A) p] :
    ∃ D : Subfield E, residue A '' (D : Set E) = Set.univ ∧ Powers A p D := by
  obtain ⟨D,_,hd,hm⟩ := zorn_le_nonempty₀ {D | Powers A p D} (by
    intro c hc h y hy
    refine ⟨sSup c,?_,fun _ hz => le_sSup hz⟩
    intro x hx hn
    obtain ⟨s,hs,hx⟩ := (Subfield.mem_sSup_of_directedOn ⟨y,hy⟩ h.directedOn).mp hx
    exact hc hs x hx hn) ⊥ (prime_powers A p hp)
  refine ⟨D, Set.eq_univ_of_forall (fun a => ?_),hd⟩
  let V := A.comap (algebraMap D E)
  have h : IsValuedEmbedding V A (algebraMap D E) := extends_iff_comap.mpr rfl
  letI := (residueMap h).toAlgebra
  have he (x : Dˣ) : ∃ n : ℤ, A.valuation (algebraMap D E x) = A.valuation ((p : E)^n) :=
    hd _ (x : D).property ((_root_.map_ne_zero (algebraMap D E)).mpr x.ne_zero)
  have back (x : E) (hx : Powers A p D⟮x⟯.toSubfield) : x ∈ D :=
    hm hx (show D ≤ D⟮x⟯.toSubfield from fun z hz =>
      D⟮x⟯.algebraMap_mem (⟨z,hz⟩ : D)) (mem_adjoin_simple_self D x)
  by_cases ha : IsAlgebraic (Residue V) a
  · obtain ⟨q,eq,m⟩ := lift_poly (minpoly.monic ha.isIntegral)
    obtain ⟨x,hx,ex⟩ := lift_split (q.map (integralMap h)) (IsAlgClosed.splits _)
      (((m.map _).map _).ne_zero) a (by rw [lift_eq,eq]; exact minpoly.aeval _ _)
    have hu := minimal_lift_degree h x q m (by rw [hx]; exact eq) ex
    exact ⟨x,back x (unram_powers h he hu),(residue_integral A x).trans hx⟩
  obtain ⟨x,rfl⟩ := residue_surj A a
  exact ⟨x,back x (gauss_one h he x ha).1,rfl⟩


private lemma change_base {K L R : Type*} [Field K] [Field L] [Field R]
    [Algebra K R] [Algebra L R] (e : Set.range (algebraMap K R) = Set.range (algebraMap L R)) :
    ∃ f : K ≃+* L, (algebraMap L R).comp f.toRingHom =
      (RingEquiv.refl R).toRingHom.comp (algebraMap K R) := by
  have he : (algebraMap K R).fieldRange = (algebraMap L R).fieldRange := SetLike.coe_injective e
  refine ⟨((algebraMap K R).rangeRestrictFieldEquiv.trans
    (RingEquiv.subfieldCongr he)).trans (algebraMap L R).rangeRestrictFieldEquiv.symm,?_⟩
  exact RingHom.ext fun x => (algebraMap L R).rangeRestrictFieldEquiv_apply_symm_apply
    ((RingEquiv.subfieldCongr he) ((algebraMap K R).rangeRestrictFieldEquiv x))

private lemma same_trans {K L R : Type*} [Field K] [Field L] [Field R]
    [Algebra K R] [Algebra L R] (e : Set.range (algebraMap K R) = Set.range (algebraMap L R))
    {x : R} (h : Transcendental L x) : Transcendental K x := by
  obtain ⟨f,hf⟩ := change_base e
  rintro ⟨q,hq,he⟩
  apply h
  refine ⟨q.map f, (Polynomial.map_ne_zero hq), ?_⟩
  exact (map_aeval_eq_aeval_map hf q x).symm.trans he

private lemma same_adjoin {K L R : Type*} [Field K] [Field L] [Field R]
    [Algebra K R] [Algebra L R] (e : Set.range (algebraMap K R) = Set.range (algebraMap L R))
    (x : R) : (K⟮x⟯ : Set R) = (L⟮x⟯ : Set R) := by
  change (K⟮x⟯.toSubfield : Set R) = (L⟮x⟯.toSubfield : Set R)
  rw [adjoin_toSubfield, adjoin_toSubfield, e]

open private restrict_extension from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Conjugacy
open private closure_hens from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Henselization

private lemma generate [Algebra E F] [FiniteDimensional E F]
    (h : IsValuedEmbedding A B (algebraMap E F))
    (he : ramificationIndex h = 1) (hd : DegreeEquality h)
    (x : B) :
    letI := (residueMap h).toAlgebra
    (Residue A)⟮ρ B x⟯ = ⊤ → E⟮(x : F)⟯ = ⊤ := by
  letI := (residueMap h).toAlgebra
  intro hx
  let M := E⟮(x : F)⟯
  let V := B.comap (algebraMap M F)
  have i := restrict_extension h M
  have j := Gauss.incl B M
  letI := (residueMap i).toAlgebra
  let f : Residue V →ₐ[Residue A] Residue B :=
    { residueMap j with
      commutes' := fun z => DFunLike.congr_fun (side_comp i j h).2.symm z }
  have sur : Function.Surjective f := by
    have le : (Residue A)⟮ρ B x⟯ ≤ f.fieldRange := by
      apply adjoin_simple_le_iff.mpr
      let y : V := ⟨AdjoinSimple.gen E (x : F),x.property⟩
      exact ⟨ρ V y,IsLocalRing.ResidueField.map_residue (integralMap j) y⟩
    rw [hx] at le
    exact fun a => le (mem_top : a ∈ (⊤ : IntermediateField (Residue A) (Residue B)))
  have ef : residueDegree i = residueDegree h :=
    (AlgEquiv.ofBijective f ⟨f.injective,sur⟩).toLinearEquiv.finrank_eq
  obtain ⟨hi,_,hi'⟩ := fundamental_inequality i inferInstance
  have lo := (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hi.index_ne_zero)).trans hi'
  unfold DegreeEquality at hd
  rw [he,one_mul] at hd
  rw [ef,← hd] at lo
  apply eq_of_le_of_finrank_le le_top
  exact (LinearMap.finrank_le_finrank_of_injective
    (f := (⊤ : IntermediateField E F).val.toLinearMap) Subtype.val_injective).trans lo

private lemma compositum [Algebra E F] (H M : IntermediateField E F)
    (hh : IsHenselization.{u,v,v} (B.comap (algebraMap E F)) (B.comap (algebraMap H F)))
    [FiniteDimensional H F] (hb : Henselian B) (x : F) (hx : x ∈ M)
    (hg : H⟮x⟯ = ⊤) :
    IsHenselization.{v,v,v} (B.comap (algebraMap M F)) B := by
  haveI := hh.1
  haveI := Algebra.IsAlgebraic.trans E H F
  haveI := Algebra.IsAlgebraic.tower_top (K := E) M (A := F)
  refine ⟨inferInstance, Gauss.incl B M, hb, ?_⟩
  intro L _ C hc f hf
  have h0 := embedding_comp (restrict_extension
    (show IsValuedEmbedding (B.comap (algebraMap E F)) B (algebraMap E F) from
      extends_iff_comap.mpr rfl) M) hf
  obtain ⟨g,⟨hvg,eg⟩,_⟩ := hh.extend_unique hc h0
  let P := AlgebraicClosure L
  let j := algebraMap L P
  obtain ⟨U,hj⟩ := exists_extension C j
  let Q := AlgebraicClosure F
  let k := algebraMap F Q
  obtain ⟨V,hk⟩ := exists_extension B k
  haveI : IsAlgClosure M Q := ⟨inferInstance, Algebra.IsAlgebraic.trans M F Q⟩
  obtain ⟨d,hd,ed⟩ := extend_valued_embedding (K := M) (L := Q)
    (embedding_comp (Gauss.incl B M) hk) (embedding_comp hf hj)
  let b := d.comp k
  have vb : IsValuedEmbedding B U b := embedding_comp hk hd
  have eb (a : M) : b a = j (f a) := ed a
  have bg : b.comp (algebraMap H F) = j.comp g := by
    apply (hh.extend_unique (closure_hens U) (embedding_comp h0 hj)).unique
    · exact ⟨embedding_comp (Gauss.incl B H) vb,
        RingHom.ext fun a => eb (algebraMap E M a)⟩
    · exact ⟨embedding_comp hvg hj, by rw [RingHom.comp_assoc,eg]⟩
  have span (S : Subfield F) (hH : ∀ a : H, (a : F) ∈ S) (hm : ∀ a : M, (a : F) ∈ S)
      (y : F) : y ∈ S := by
    have le : H⟮x⟯.toSubfield ≤ S := by
      rw [adjoin_toSubfield]
      apply Subfield.closure_le.mpr
      rintro _ (⟨a,rfl⟩|e)
      · exact hH a
      · rw [Set.mem_singleton_iff] at e
        subst_vars
        exact hm ⟨_,hx⟩
    exact le (show y ∈ H⟮x⟯ by rw [hg]; trivial)
  have hr (y : F) : b y ∈ j.fieldRange :=
    span (j.fieldRange.comap b) (fun a => ⟨g a,(DFunLike.congr_fun bg a).symm⟩)
      (fun a => ⟨f a,(eb a).symm⟩) y
  let l := j.rangeRestrictFieldEquiv.symm.toRingHom.comp (b.codRestrict j.fieldRange hr)
  have el (y : F) : j (l y) = b y :=
    j.rangeRestrictFieldEquiv_apply_symm_apply ⟨_,hr y⟩
  have vl : IsValuedEmbedding B C l := by
    intro a c
    rw [hj,el,el]
    exact vb a c
  have lf : l.comp (algebraMap M F) = f :=
    RingHom.ext fun a => j.injective ((el a).trans (eb a))
  refine ⟨l,⟨vl,lf⟩,?_⟩
  rintro r ⟨vr,er⟩
  have restr (s : F →+* L) (vs : IsValuedEmbedding B C s)
      (es : s.comp (algebraMap M F) = f) : s.comp (algebraMap H F) = g :=
    (hh.extend_unique hc h0).unique
      ⟨embedding_comp (Gauss.incl B H) vs,
        RingHom.ext fun a => DFunLike.congr_fun es (algebraMap E M a)⟩ ⟨hvg,eg⟩
  exact RingHom.ext (span (r.eqLocusField l)
    (fun a => DFunLike.congr_fun ((restr r vr er).trans (restr l vl lf).symm) a)
    (fun a => DFunLike.congr_fun (er.trans lf.symm) a))

theorem coefficientLift : Laws.coefficientLift.{u,v} := by
  intro K _ F _ _ A B i p t h
  obtain ⟨⟨hp,hc,ha,hb,_⟩,ht,H,hh,_,hf,j,he,hd,hs,hr⟩ := h
  haveI := (residueMap i).charP (residueMap i).injective p
  obtain ⟨D,hD,hpD⟩ := coeff_base A p hp
  refine ⟨D,hD,hpD,?_⟩
  letI : Algebra D F := ((algebraMap K F).comp D.subtype).toAlgebra
  let V := A.comap D.subtype
  have d : IsValuedEmbedding V A D.subtype := extends_iff_comap.mpr rfl
  have k : IsValuedEmbedding V B (algebraMap D F) := embedding_comp d i
  letI := (residueMap i).toAlgebra
  letI := (residueMap k).toAlgebra
  have eq : Set.range (algebraMap (Residue V) (Residue B)) =
      Set.range (algebraMap (Residue A) (Residue B)) := by
    have sur : Function.Surjective (residueMap d) := by
      intro a
      obtain ⟨x,hx,rfl⟩ := (show a ∈ residue A '' (D : Set K) by rw [hD]; trivial)
      exact ⟨_,residueMap_residue d (⟨x,hx⟩ : D)⟩
    change Set.range (residueMap k) = Set.range (residueMap i)
    rw [(side_comp d i k).2]
    exact sur.range_comp _
  have pv (x : Dˣ) : ∃ n : ℤ,
      B.valuation (algebraMap D F x) = B.valuation ((p : F)^n) := by
    obtain ⟨n,en⟩ := hpD _ (x : D).property ((_root_.map_ne_zero D.subtype).mpr x.ne_zero)
    refine ⟨n,?_⟩
    have e := val_eq i en
    rw [map_zpow₀, map_natCast] at e
    exact e
  obtain ⟨pt,rt⟩ := gauss_one k pv t (same_trans eq ht.2)
  let T := D⟮t⟯
  let W := B.comap (algebraMap T F)
  let U := B.comap (algebraMap H F)
  have l : IsValuedEmbedding W B (algebraMap T F) := Gauss.incl B T
  letI := (residueMap l).toAlgebra
  letI := (residueMap j).toAlgebra
  have er : Set.range (algebraMap (Residue U) (Residue B)) =
      Set.range (algebraMap (Residue W) (Residue B)) :=
    hr.trans (((image_res (B := B) T).symm.trans (rt.trans (same_adjoin eq _))).symm)
  haveI : FiniteDimensional (Residue U) (Residue B) := (fundamental_inequality j hf).2.1
  haveI : Algebra.IsSeparable (Residue U) (Residue B) := hs
  obtain ⟨a,hgen⟩ := Field.exists_primitive_element (Residue U) (Residue B)
  obtain ⟨e,ee⟩ := change_base er
  have sep : IsSeparable (Residue W) a :=
    IsSeparable.of_equiv_equiv e (RingEquiv.refl _) ee (Algebra.IsSeparable.isSeparable _ a)
  obtain ⟨_,_,_,x,hx,_,hu⟩ := lift_minimal_residue l a hb sep
  refine ⟨x,l,hu,?_,?_,?_⟩
  · obtain ⟨_,_,_,_,_,_,ex⟩ := hu
    rw [image_res]
    exact ex.trans (by rw [hx, ← same_adjoin er, hgen]; rfl)
  · exact unram_powers l (fun z => pt _ (z : T).property
      ((_root_.map_ne_zero (algebraMap T F)).mpr z.ne_zero)) hu
  · let F₀ := T⟮(x : F)⟯
    let M := adjoin K (F₀ : Set F)
    have le : K⟮t⟯ ≤ M := adjoin_simple_le_iff.mpr
      (subset_adjoin K _ (F₀.algebraMap_mem (AdjoinSimple.gen D t)))
    have gen := generate j he hd x (by rw [hx]; exact hgen)
    exact compositum H (IntermediateField.extendScalars le) hh hb x
      (show (x : F) ∈ M from subset_adjoin K _ (mem_adjoin_simple_self T (x : F))) gen

end JointFoundations.FND03.Valued
