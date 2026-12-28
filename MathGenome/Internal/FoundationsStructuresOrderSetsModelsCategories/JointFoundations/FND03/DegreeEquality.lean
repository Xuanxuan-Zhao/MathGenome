import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.DegreeEquality
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.ClosedDegree
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.OneDegree
noncomputable section
namespace JointFoundations.FND03.Valued
open IntermediateField Cardinal
open private degree_one degree_trans from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.TamePart
open private sidesTower hensImmediate from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.CoordinateChange
open private rrFactors from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.NoDefect
open private restrict_extension from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Conjugacy
universe u v
set_option linter.style.haveILetI false
namespace Stability
variable {K : Type u} [Field K] {F H : Type v} [Field F] [Field H]
  {A : ValuationSubring K} {B : ValuationSubring F} {C : ValuationSubring H}

/-- Realize the finite extension in the universe tested by Defectless. -/
lemma finiteDegree [Algebra K F] (i : IsValuedEmbedding A B (algebraMap K F))
    (d : Defectless A) [FiniteDimensional K F] : DegreeEquality i := by
  let f : F →ₐ[K] AlgebraicClosure K := IsAlgClosed.lift
  let E := f.fieldRange
  let e : E ≃ₐ[K] F := (AlgEquiv.ofInjectiveField f).symm
  letI := e.toAlgHom.toAlgebra
  haveI : IsScalarTower K E F := IsScalarTower.of_algebraMap_eq fun x => (e.commutes x).symm
  haveI : FiniteDimensional K E := e.symm.toLinearEquiv.finiteDimensional
  have one : Module.finrank E F = 1 := Module.finrank_of_bijective_algebraMap e.bijective
  haveI : FiniteDimensional E F := Module.finite_of_finrank_pos (one.symm ▸ Nat.one_pos)
  let V := B.comap (algebraMap E F)
  have b : IsValuedEmbedding V B (algebraMap E F) := extends_iff_comap.mpr rfl
  have a : IsValuedEmbedding A V (algebraMap K E) := by
    intro x y
    rw [b,← IsScalarTower.algebraMap_apply,← IsScalarTower.algebraMap_apply]
    exact i x y
  exact degree_trans a b i (d E V a inferInstance) (degree_one b one)

lemma finiteUp [Algebra K F] (i : IsValuedEmbedding A B (algebraMap K F))
    (d : Defectless A) [FiniteDimensional K F] : Defectless B := by
  intro L _ _ D j fin
  letI := ((algebraMap F L).comp (algebraMap K F)).toAlgebra
  haveI : IsScalarTower K F L := IsScalarTower.of_algebraMap_eq' rfl
  haveI := Module.Finite.trans (R := K) F L
  have k : IsValuedEmbedding A D (algebraMap K L) := embedding_comp i j
  have eq := finiteDegree k d
  obtain ⟨e,r,_⟩ := tower_degrees i j k inferInstance fin
  unfold DegreeEquality at eq ⊢
  rw [← Module.finrank_mul_finrank K F L,e,r,mul_mul_mul_comm (ramificationIndex i),
    ← show Module.finrank K F = _ from finiteDegree i d] at eq
  exact Nat.eq_of_mul_eq_mul_left Module.finrank_pos eq

section
variable [Algebra K F] [Algebra F H] [Algebra K H] [IsScalarTower K F H]
  (i : IsValuedEmbedding A B (algebraMap K F))
  (j : IsValuedEmbedding B C (algebraMap F H))
  (k : IsValuedEmbedding A C (algebraMap K H))

include i in
lemma descend (nd : NoTranscendenceDefect k) (fin : Algebra.trdeg K H < ℵ₀) :
    NoTranscendenceDefect j := by
  obtain ⟨vmap,r⟩ := sidesTower i j k
  have vr : rationalRank k ≤ rationalRank i + rationalRank j := by
    rw [← lift_id (rationalRank k),← lift_id (rationalRank i),← lift_id (rationalRank j)]
    apply rrFactors (valueHom j) (AddMonoidHom.id _) _ _ _ Function.surjective_id
    · rintro _ ⟨_,⟨x,rfl⟩,rfl⟩
      exact ⟨_,(congrFun vmap x).symm⟩
    · rintro _ ⟨x,rfl⟩
      exact ⟨_,congrFun vmap x⟩
    · exact fun g => ⟨g,rfl⟩
    · rintro x ⟨g,hg⟩
      change valueHom j g = x at hg
      exact ⟨g,by rw [hg,sub_self]; exact AddSubgroup.zero_mem _⟩
  letI := (residueMap i).toAlgebra
  letI := (residueMap j).toAlgebra
  letI := (residueMap k).toAlgebra
  haveI : IsScalarTower (Residue A) (Residue B) (Residue C) :=
    IsScalarTower.of_algebraMap_eq' r
  change Algebra.trdeg K H = rationalRank k + Algebra.trdeg (Residue A) (Residue C) at nd
  rw [← trdeg_add_eq K F] at fin
  refine le_antisymm ((add_le_add_iff_of_lt_aleph0 (add_lt_aleph0_iff.mp fin).1).mp ?_)
    (Gauss.inequality j)
  rw [add_comm, trdeg_add_eq,nd,← trdeg_add_eq (Residue A) (Residue B)]
  apply (add_le_add_left vr _).trans
  rw [add_add_add_comm,add_comm]
  exact add_le_add_right (Gauss.inequality i) _

include j in
lemma immediateUp (im : Immediate j) (nd : NoTranscendenceDefect i)
    [Algebra.IsAlgebraic F H] : NoTranscendenceDefect k := by
  obtain ⟨vmap,r⟩ := sidesTower i j k
  let e := AddEquiv.ofBijective (valueHom j) ⟨(side_embeddings j).1,im.1⟩
  let q := QuotientAddGroup.map (valueHom k).range (valueHom i).range e.symm.toAddMonoidHom
    (by
      rintro _ ⟨x,rfl⟩
      exact ⟨x, (e.symm_apply_apply (valueHom i x)).symm.trans
        (congrArg e.symm (congrFun vmap x).symm)⟩)
  have sur : Function.Surjective q := by
    intro x
    obtain ⟨y,rfl⟩ := QuotientAddGroup.mk'_surjective (valueHom i).range x
    exact ⟨QuotientAddGroup.mk' _ (e y),congrArg (QuotientAddGroup.mk' _) (e.symm_apply_apply y)⟩
  have vr : rationalRank i ≤ rationalRank k :=
    LinearMap.rank_le_of_surjective (q.toIntLinearMap.baseChange ℚ)
      (LinearMap.baseChange_surjective ℚ sur)
  letI := (residueMap i).toAlgebra
  letI := (residueMap j).toAlgebra
  letI := (residueMap k).toAlgebra
  haveI : IsScalarTower (Residue A) (Residue B) (Residue C) :=
    IsScalarTower.of_algebraMap_eq' r
  haveI := residue_algebraic j
  change Algebra.trdeg K F = rationalRank i + Algebra.trdeg (Residue A) (Residue B) at nd
  refine le_antisymm ?_ (Gauss.inequality k)
  rw [← trdeg_add_eq K F,trdeg_eq_zero (R := F),add_zero,nd,
    ← trdeg_add_eq (A := Residue C) (Residue A) (Residue B),trdeg_eq_zero (R := Residue B),add_zero]
  exact add_le_add_left vr _
end

lemma parameter [Algebra K H] (i : IsValuedEmbedding A C (algebraMap K H))
    (nd : NoTranscendenceDefect i) (ne : Algebra.trdeg K H ≠ 0) :
    ∃ t : H, ValueTranscendental i t ∨ ResidueTranscendental i t := by
  letI := (residueMap i).toAlgebra
  by_cases alg : Algebra.IsAlgebraic (Residue A) (Residue C)
  · have pos : 0 < rationalRank i := by
      change Algebra.trdeg K H = rationalRank i + Algebra.trdeg (Residue A) (Residue C) at nd
      rw [trdeg_eq_zero (R := Residue A),add_zero] at nd
      exact pos_of_ne_zero (nd ▸ ne)
    obtain ⟨z,hz⟩ := rank_pos_iff_exists_ne_zero.mp pos
    by_contra bad
    apply hz
    clear hz
    induction z using TensorProduct.inductionOn with
    | add _ _ h k => rw [h,k,add_zero]
    | tmul a b =>
      let D := (valueHom i).range
      obtain ⟨g,rfl⟩ := QuotientAddGroup.mk'_surjective D b
      obtain ⟨x,rfl⟩ := finiteValue_surjective C g
      have ex : ∃ n : ℕ, 0 < n ∧ n • finiteValue C x ∈ D := by
        by_contra h
        exact bad ⟨x,.inl ⟨x.ne_zero,fun n hn hn' => h ⟨n,hn,by simpa [D] using hn'⟩⟩⟩
      obtain ⟨n,hn,mem⟩ := ex
      have eq : (n : ℤ) • QuotientAddGroup.mk' D (finiteValue C x) = 0 := by
        rw [← map_zsmul,Nat.cast_smul_eq_nsmul ℤ]
        exact (QuotientAddGroup.eq_zero_iff _).mpr mem
      have mul := congrArg (fun y => TensorProduct.tmul ℤ (a / n) y) eq
      rw [TensorProduct.tmul_smul,TensorProduct.tmul_zero] at mul
      rw [TensorProduct.smul_tmul',zsmul_eq_mul,Int.cast_natCast,mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hn.ne')] at mul
      exact mul
  · have ex : ∃ x : Residue C, Transcendental (Residue A) x := by
      by_contra h
      exact alg ⟨fun x => Classical.byContradiction fun hx => h ⟨x,hx⟩⟩
    obtain ⟨x,hx⟩ := ex
    obtain ⟨t,rfl⟩ := residue_surj C x
    exact ⟨t,.inr ⟨(residue_ne_zero_iff C t).mp hx.ne_zero,hx⟩⟩

lemma positive [Algebra K F] (i : IsValuedEmbedding A B (algebraMap K F)) {t : F}
    (ht : ValueTranscendental i t ∨ ResidueTranscendental i t) :
    0 < Algebra.trdeg K F := by
  apply pos_of_ne_zero
  intro e
  haveI := trdeg_eq_zero_iff.mp e
  rcases ht with ⟨hn,h⟩|h
  · obtain ⟨n,hn',a,ha⟩ := value_torsion i (finiteValue B (Units.mk0 t hn))
    exact h n hn' ⟨a,ha.symm⟩
  · letI := (residueMap i).toAlgebra
    exact h.2 ((residue_algebraic i).isAlgebraic _)

lemma enlarge (one : Laws.oneDegree.{v,v}) (hc : Henselian C)
    {R : Type v} [Field R] [Algebra R H] {V : ValuationSubring R}
    (i : IsValuedEmbedding V C (algebraMap R H)) (hv : Henselian V) (d : Defectless V)
    (E : IntermediateField R H) (s : E) (gen : R⟮s⟯ = ⊤)
    (ht : ValueTranscendental i s ∨ ResidueTranscendental i s) :
    ∃ G : IntermediateField R H, Henselian (C.comap (algebraMap G H)) ∧
      Defectless (C.comap (algebraMap G H)) ∧ 0 < Algebra.trdeg R G := by
  let W := C.comap (algebraMap E H)
  have a : IsValuedEmbedding V W (algebraMap R E) := restrict_extension i E
  have b : IsValuedEmbedding W C (algebraMap E H) := Gauss.incl C E
  have down := RankOneDegree.parameterDown b a i (s := s)
  have hs : ValueTranscendental a s ∨ ResidueTranscendental a s := ht.imp down.1 down.2
  obtain ⟨G,hg⟩ := RankOneDegree.hensInside (E := E) hc
  have dg := one hv d a s gen hs hg
  refine ⟨G.restrictScalars R,hg.2.2.1,dg,?_⟩
  change 0 < Algebra.trdeg R G
  rw [← trdeg_add_eq R E]
  exact lt_of_lt_of_le (positive a hs) le_self_add

lemma finish (S : Set H) (fs : S.Finite)
    {R : Type v} [Field R] [Algebra R H] {V : ValuationSubring R}
    (i : IsValuedEmbedding V C (algebraMap R H))
    (hv : Henselian V) (d : Defectless V) (z : Algebra.trdeg R H = 0)
    (minimal : ∀ E : IntermediateField R H, S ⊆ E →
      Henselian (C.comap (algebraMap E H)) → E = ⊤) : Defectless C := by
  haveI := trdeg_eq_zero_iff.mp z
  haveI := fs.to_subtype
  have fd : FiniteDimensional R (adjoin R S) :=
    finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  have eq := minimal (adjoin R S) (subset_adjoin R S)
    (henselian_algebraic hv (restrict_extension i _))
  rw [eq] at fd
  haveI : FiniteDimensional R H := Module.Finite.equiv
    (IntermediateField.topEquiv (F := R) (E := H)).toLinearEquiv
  exact finiteUp i d

lemma nextField (one : Laws.oneDegree.{v,v}) (hc : Henselian C)
    {R : Type v} [Field R] [Algebra R H] {V : ValuationSubring R}
    (i : IsValuedEmbedding V C (algebraMap R H)) (hv : Henselian V) (d : Defectless V)
    (nd : NoTranscendenceDefect i) (z : Algebra.trdeg R H ≠ 0) :
    ∃ G : IntermediateField R H, Henselian (C.comap (algebraMap G H)) ∧
      Defectless (C.comap (algebraMap G H)) ∧ 0 < Algebra.trdeg R G := by
    obtain ⟨t,ht⟩ := parameter i nd z
    let E := R⟮t⟯
    let s : E := ⟨t,mem_adjoin_simple_self R t⟩
    exact enlarge one hc i hv d E s (ClosedDegree.genSelf t) ht

lemma dropDegree {R : Type v} [Field R] [Algebra R H] (G : IntermediateField R H)
    (pos : 0 < Algebra.trdeg R G) (fin : Algebra.trdeg R H < ℵ₀) :
    Algebra.trdeg G H < Algebra.trdeg R H := by
      rw [← trdeg_add_eq R G] at fin ⊢
      simpa using (add_lt_add_iff_of_right_lt_aleph0 (add_lt_aleph0_iff.mp fin).2).mpr pos

lemma minimalUp {R : Type u} [Field R] [Algebra R H] (G : Type v) [Field G]
    [Algebra R G] [Algebra G H] [IsScalarTower R G H]
    {S : Set H}
    (minimal : ∀ E : IntermediateField R H, S ⊆ E →
      Henselian (C.comap (algebraMap E H)) → E = ⊤) :
    ∀ L : IntermediateField G H, S ⊆ L →
      Henselian (C.comap (algebraMap L H)) → L = ⊤ := by
    intro L hL hl
    apply restrictScalars_injective R
    exact minimal (L.restrictScalars R) hL hl

/-- The finite set S generates H after henselization. Minimality is
preserved when we enlarge the field of constants inside H. -/
lemma iterate (one : Laws.oneDegree.{v,v}) (hc : Henselian C)
    (S : Set H) (fs : S.Finite) (n : ℕ)
    {R : Type v} [Field R] [Algebra R H] {V : ValuationSubring R}
    (i : IsValuedEmbedding V C (algebraMap R H))
    (hv : Henselian V) (d : Defectless V) (nd : NoTranscendenceDefect i)
    (fin : Algebra.trdeg R H < ℵ₀) (bound : (Algebra.trdeg R H).toNat < n)
    (minimal : ∀ E : IntermediateField R H, S ⊆ E →
      Henselian (C.comap (algebraMap E H)) → E = ⊤) : Defectless C := by
  induction n generalizing R with
  | zero => exact False.elim (Nat.not_lt_zero _ bound)
  | succ n ih =>
    by_cases z : Algebra.trdeg R H = 0
    · exact finish S fs i hv d z minimal
    obtain ⟨G,hg,dg,pos⟩ := nextField one hc i hv d nd z
    let U := C.comap (algebraMap G H)
    have c : IsValuedEmbedding V U (algebraMap R G) := restrict_extension i G
    have j : IsValuedEmbedding U C (algebraMap G H) := Gauss.incl C G
    have lt := dropDegree G pos fin
    exact ih j hg dg (descend c j i nd fin) (lt.trans fin)
      (lt_of_lt_of_le (toNat_lt_toNat lt fin) (Nat.le_of_lt_succ bound))
      (minimalUp G minimal)

lemma generators [Algebra K F] [Algebra F H] [Algebra K H] [IsScalarTower K F H]
    (h : IsHenselization.{v,v,v} B C)
    (fg : (⊤ : IntermediateField K F).FG) :
    ∃ S : Set H, S.Finite ∧ ∀ E : IntermediateField K H, S ⊆ E →
      Henselian (C.comap (algebraMap E H)) → E = ⊤ := by
  obtain ⟨X,fx,gen⟩ := fg_def.mp fg
  let f := IsScalarTower.toAlgHom K F H
  refine ⟨f '' X,fx.image f,?_⟩
  intro E sub he
  have le : adjoin K X ≤ E.comap f := adjoin_le_iff.mpr fun x hx => sub ⟨x,hx,rfl⟩
  rw [gen] at le
  let g := f.codRestrict E.toSubalgebra (fun x => le (show x ∈ (⊤ : IntermediateField K F) from mem_top))
  have a : IsValuedEmbedding B (C.comap (algebraMap E H)) g.toRingHom := by
    intro x y
    exact (h.2.1 x y).trans (Gauss.incl C E (g x) (g y)).symm
  obtain ⟨l,⟨hl,el⟩,_⟩ := h.extend_unique he a
  have eq : (algebraMap E H).comp l = RingHom.id H := by
    apply (h.extend_unique h.2.2.1 h.2.1).unique
    · refine ⟨embedding_comp hl (Gauss.incl C E),?_⟩
      rw [RingHom.comp_assoc,el]
      rfl
    · exact ⟨embedding_id C,rfl⟩
  exact top_unique fun x _ => (show (l x : H) = x from DFunLike.congr_fun eq x) ▸ (l x).property

end Stability

open Stability

theorem degreeEquality_conditional.{a,b} : Laws.oneDegree.{b,b} → Laws.degreeEquality.{a,b} := by
  intro one K _ F H _ _ _ _ A B C i ha d fg nd h
  by_cases hz : CharZero (Residue C)
  · intro L _ _ D j fd
    exact charZero_degree j h.2.2.1 hz fd
  letI := ((algebraMap F H).comp (algebraMap K F)).toAlgebra
  haveI : IsScalarTower K F H := IsScalarTower.of_algebraMap_eq' rfl
  haveI := h.1
  haveI := fg_top_iff.mp fg
  have k : IsValuedEmbedding A C (algebraMap K H) := embedding_comp i h.2.1
  have nk := immediateUp i h.2.1 k (hensImmediate h) nd
  have fin : Algebra.trdeg K H < ℵ₀ := by
    rw [← trdeg_add_eq K F,trdeg_eq_zero (R := F),add_zero]
    exact trdeg_lt_aleph0 K F
  obtain ⟨S,fs,minimal⟩ := generators (K := K) h fg
  let R : IntermediateField K H := ⊥
  let V := C.comap (algebraMap R H)
  have a : IsValuedEmbedding A V (algebraMap K R) := restrict_extension k R
  have j : IsValuedEmbedding V C (algebraMap R H) := Gauss.incl C R
  have fR : Algebra.trdeg R H < ℵ₀ := by
    rw [← trdeg_add_eq K R] at fin
    exact (add_lt_aleph0_iff.mp fin).2
  apply iterate one h.2.2.1 S fs _ j (henselian_algebraic ha a) (finiteUp a d)
    (descend a j k nk fin) fR (Nat.lt_succ_self _)
  exact minimalUp R minimal

end JointFoundations.FND03.Valued

universe v8_closure_4e9f76a2c88942a4_u0 v8_closure_4e9f76a2c88942a4_u1
theorem _root_.«JointFoundations».«FND03».«Valued».«degreeEquality» : _root_.«JointFoundations».«FND03».«Valued».«Laws».«degreeEquality».{v8_closure_4e9f76a2c88942a4_u0, v8_closure_4e9f76a2c88942a4_u1} :=
  @_root_.«JointFoundations».«FND03».«Valued».«degreeEquality_conditional».{v8_closure_4e9f76a2c88942a4_u0, v8_closure_4e9f76a2c88942a4_u1} (@_root_.«JointFoundations».«FND03».«Valued».«oneDegree».{v8_closure_4e9f76a2c88942a4_u1, v8_closure_4e9f76a2c88942a4_u1})
