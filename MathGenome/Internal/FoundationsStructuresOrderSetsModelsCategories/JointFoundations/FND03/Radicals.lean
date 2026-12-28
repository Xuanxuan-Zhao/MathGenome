import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.LiftResidue
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.Radicals

noncomputable section
namespace JointFoundations.FND03.Valued
open Polynomial IntermediateField
universe u v w
variable {K : Type u} [Field K] {L : Type v} [Field L] [Algebra K L]
    {A : ValuationSubring K} {B : ValuationSubring L}
set_option maxHeartbeats 800000

private theorem power_degree (x : L) (d : ℕ) (hd : 0 < d) (a : K)
    (hx : x ^ d = algebraMap K L a) (ht : K⟮x⟯ = ⊤) :
    FiniteDimensional K L ∧ Module.finrank K L ≤ d := by
  have hm := monic_X_pow_sub_C a hd.ne'
  have he : aeval x (X ^ d - C a) = 0 := by simp [hx]
  have hi : IsIntegral K x := ⟨_, hm, he⟩
  have hf : FiniteDimensional K K⟮x⟯ := adjoin.finiteDimensional hi
  rw [ht] at hf
  refine ⟨Module.Finite.equiv (IntermediateField.topEquiv (F := K) (E := L)).toLinearEquiv, ?_⟩
  rw [← IntermediateField.finrank_top', ← ht, adjoin.finrank hi]
  exact (natDegree_le_natDegree (minpoly.min K x hm he)).trans
    natDegree_X_pow_sub_C.le

private theorem cast_nonzero (R : Type*) [Field R] {p d : ℕ} (hp : ExpChar R p)
    (hd : 0 < d) (hc : d.Coprime p) : (d : R) ≠ 0 := by
  cases hp with
  | zero => exact Nat.cast_ne_zero.mpr hd.ne'
  | @prime q hq _ =>
    exact fun e => (hq.coprime_iff_not_dvd.mp hc.symm) ((CharP.cast_eq_zero_iff R _ d).mp e)

private theorem unit_lift (h : IsValuedEmbedding A B (algebraMap K L))
    (ha : Henselian A) (s : B) (hs : IsUnit s) (d : ℕ) (hd : 0 < d)
    (hc : d.Coprime (ringExpChar (Residue A))) (c : K)
    (he : algebraMap K L c = (s : L) ^ d) : UnramifiedGenerator h s := by
  have hm : c ∈ A := (h.mem_iff c).mpr (he.symm ▸ B.pow_mem s.property d)
  let z : A := ⟨c, hm⟩
  have eq : integralMap h z = s ^ d := by
    apply Subtype.ext
    change algebraMap K L c = B.subtype (s ^ d)
    rw [map_pow]
    exact he
  have hn := cast_nonzero _ (ringExpChar.expChar (Residue A)) hd hc
  have hn' : (d : Residue B) ≠ 0 := by
    simpa using (map_ne_zero_iff (residueMap h) (residueMap h).injective).mpr hn
  have hu : IsLocalRing.residue B s ≠ 0 := by rwa [IsLocalRing.residue_ne_zero_iff_isUnit]
  refine (simple_lift_base_change h s (X ^ d - C z) ha (monic_X_pow_sub_C z hd.ne') ?_ ?_).1
  · simp [eq]
  · simp [derivative_X_pow, hn', hu]

private theorem extract_unit (h : IsValuedEmbedding A B (algebraMap K L))
    (r : Lˣ) (n : ℕ) (a : K) (ha : Henselian A) (hn : 0 < n)
    (hc : n.Coprime (ringExpChar (Residue A))) (hr : (r : L) ^ n = algebraMap K L a) :
    let m := addOrderOf (↑(finiteValue B r) : Gamma B ⧸ (valueHom h).range)
    m ∣ n ∧ ∃ b : Kˣ, valueHom h (finiteValue A b) = m • finiteValue B r ∧
      ∃ s : B, IsUnit s ∧ (s : L) = (r : L) ^ m / algebraMap K L b ∧
        (s : L) ^ (n / m) ∈ Set.range (algebraMap K L) ∧ UnramifiedGenerator h s := by
  intro m
  have hne : a ≠ 0 := by
    intro e
    exact pow_ne_zero n r.ne_zero (hr.trans (by rw [e, map_zero]))
  have dv : m ∣ n := by
    apply addOrderOf_dvd_iff_nsmul_eq_zero.mpr
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff, ← finiteValue_pow]
    refine ⟨finiteValue A (Units.mk0 a hne), ?_⟩
    change valueMap h _ = _
    rw [valueMap_finiteValue]
    exact congrArg (finiteValue B) (Units.ext (by simpa using hr.symm))
  have mem : m • finiteValue B r ∈ (valueHom h).range := by
    rw [← QuotientAddGroup.eq_zero_iff, QuotientAddGroup.mk_nsmul]
    exact addOrderOf_nsmul_eq_zero _
  obtain ⟨g, hg⟩ := mem
  obtain ⟨b, rfl⟩ := finiteValue_surjective A g
  have he : finiteValue B (r ^ m) =
      finiteValue B (Units.map (algebraMap K L).toMonoidHom b) := by
    rw [finiteValue_pow, ← valueMap_finiteValue h]
    exact hg.symm
  obtain ⟨s, hs⟩ := (finiteValue_eq_iff B _ _).mp he
  have eq : ((s : B) : L) = (r : L) ^ m / algebraMap K L b := by simpa using hs
  have ep : algebraMap K L (a / (b : K) ^ (n / m)) = ((s : B) : L) ^ (n / m) := by
    rw [eq, div_pow, ← pow_mul, Nat.mul_div_cancel' dv, hr, map_div₀, map_pow]
  refine ⟨dv, b, hg, s, s.isUnit, eq, ⟨_, ep⟩, unit_lift h ha _ s.isUnit _ ?_ ?_ _ ep⟩
  · exact Nat.div_pos (Nat.le_of_dvd hn dv) (Nat.pos_of_dvd_of_pos dv hn)
  · exact hc.of_dvd_left (Nat.div_dvd_of_dvd dv)

private theorem tower_bound {M : Type w} [Field M] [Algebra K M] [Algebra M L]
    [IsScalarTower K M L] {C : ValuationSubring M}
    (h : IsValuedEmbedding A B (algebraMap K L))
    (i : IsValuedEmbedding A C (algebraMap K M))
    (j : IsValuedEmbedding C B (algebraMap M L))
    [FiniteDimensional K L] [FiniteDimensional K M] [FiniteDimensional M L]
    (hi : ramificationIndex i = 1) (hf : residueDegree i = Module.finrank K M)
    (r : Lˣ) (m : ℕ)
    (hm : m = addOrderOf (↑(finiteValue B r) : Gamma B ⧸ (valueHom h).range))
    (hu : Module.finrank M L ≤ m) :
    DegreeEquality h ∧ Module.finrank M L = m ∧ ramificationIndex j = m := by
  obtain ⟨he, hd, -⟩ := tower_degrees i j h inferInstance inferInstance
  rw [hi, one_mul] at he
  obtain ⟨hfin, -, -⟩ := fundamental_inequality h inferInstance
  have low : m ≤ ramificationIndex j := by
    rw [← he, hm]
    exact addOrderOf_le_card
  obtain ⟨-, hres, hineq⟩ := fundamental_inequality j inferInstance
  have pos : 0 < residueDegree j := by
    let _ := (residueMap j).toAlgebra
    have : FiniteDimensional (Residue C) (Residue B) := hres
    exact Module.finrank_pos
  have mid := (Nat.le_mul_of_pos_right (ramificationIndex j) pos).trans hineq
  have eq : Module.finrank M L = ramificationIndex j * residueDegree j :=
    le_antisymm (hu.trans (low.trans (Nat.le_mul_of_pos_right _ pos))) hineq
  refine ⟨?_, by omega, by omega⟩
  unfold DegreeEquality
  rw [← Module.finrank_mul_finrank K M L, eq, he, hd, hf, mul_left_comm]

theorem radical_defectless : Laws.radical_defectless.{u,v} := by
  intro K _ L _ _ A B h r n a ha hn hc hr ht
  have : FiniteDimensional K L := (power_degree _ _ hn _ hr ht).1
  let m := addOrderOf (↑(finiteValue B r) : Gamma B ⧸ (valueHom h).range)
  obtain ⟨dv, b, hb, s, hs, eq, ep, un⟩ := extract_unit h r n a ha hn hc hr
  let S := K⟮(s : L)⟯
  let D := B.comap S.val.toRingHom
  have j : IsValuedEmbedding D B (algebraMap S L) := extends_iff_comap.mpr rfl
  have ht' : S⟮(r : L)⟯ = ⊤ := by
    have le : K⟮(r : L)⟯ ≤ (S⟮(r : L)⟯).restrictScalars K :=
      adjoin_simple_le_iff.mpr (mem_adjoin_simple_self S _)
    rw [ht] at le
    exact top_unique fun x _ => le (IntermediateField.mem_top : x ∈ (⊤ : IntermediateField K L))
  let y : S := AdjoinSimple.gen K (s : L) * algebraMap K S b
  have hy : (r : L) ^ m = algebraMap S L y := by
    change _ = S.val (AdjoinSimple.gen K (s : L) * algebraMap K S b)
    rw [map_mul, AlgHom.commutes]
    change _ = (s : L) * algebraMap K L b
    rw [eq, div_mul_cancel₀ _ ((map_ne_zero_iff _ (algebraMap K L).injective).mpr b.ne_zero)]
  have up := (power_degree _ m (Nat.pos_of_dvd_of_pos dv hn) y hy ht').2
  obtain ⟨i, hi, hf, -⟩ := un.2.2
  obtain ⟨de, hm, hj⟩ := tower_bound h i j hi hf r m rfl up
  exact ⟨inferInstance, de, dv, b, hb, s, hs, eq, ep, un, j, hm, hj⟩

theorem radical_base_change : Laws.radical_base_change.{u,v,w} := by
  intro F _ K _ L _ _ _ V A B k h r n a ha hn hc hr ht
  let _ := ringExpChar.expChar (Residue V)
  let _ := expChar_of_injective_ringHom (residueMap k).injective (ringExpChar (Residue V))
  have hc' : n.Coprime (ringExpChar (Residue A)) := by
    rw [ringExpChar.eq (Residue A) (ringExpChar (Residue V))]
    exact hc
  have t := radical_defectless h r n _ ha hn hc' hr ht
  exact ⟨t.1, t.2.1⟩

end JointFoundations.FND03.Valued
