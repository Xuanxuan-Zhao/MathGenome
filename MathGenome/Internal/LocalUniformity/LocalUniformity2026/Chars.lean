import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Chars
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Congruences
import Mathlib.Algebra.GCDMonoid.FinsetLemmas

open scoped BigOperators
open DirichletCharacter

namespace LocalUniformity.Chars

open CharSpec

theorem primitiveInducing : primitiveInducingStatement := by
  intro q _ χ
  refine ⟨χ.conductor_ne_zero, ?_, χ.primitiveCharacter_isPrimitive,
    χ.changeLevel_primitiveCharacter, ?_⟩
  · refine ⟨χ.conductor, ⟨χ.conductor_dvd_level, χ.primitiveCharacter,
      χ.primitiveCharacter_isPrimitive, χ.changeLevel_primitiveCharacter⟩, ?_⟩
    rintro d ⟨h, ψ, hψ, hχ⟩
    exact hψ.symm.trans ((ψ.conductor_changeLevel h).symm.trans (congrArg conductor hχ))
  · intro ψ hψ
    exact changeLevel_injective χ.conductor_dvd_level (hψ.trans χ.changeLevel_primitiveCharacter.symm)

theorem induction : inductionStatement := by
  intro d q _ h χ a
  exact ⟨χ.conductor_changeLevel h, χ.changeLevel_eq_cast_of_dvd' h,
    ((changeLevel h χ).apply_eq_zero_iff a).2⟩

theorem inductionTrans : inductionTransStatement := by
  intro c d q h k χ
  exact χ.changeLevel_trans h k

theorem conjugation : conjugationStatement := by
  intro d q _ h χ a
  refine ⟨rfl, ?_, ?_⟩
  · have : NeZero d := ⟨fun hd => NeZero.ne q (Nat.eq_zero_of_zero_dvd (hd ▸ h))⟩
    rw [MulChar.star_eq_inv, conductor_inv]
  · apply MulChar.ext
    intro x
    rw [MulChar.star_apply, changeLevel_eq_cast_of_dvd, changeLevel_eq_cast_of_dvd,
      MulChar.star_apply]

theorem commonLevelProduct : commonLevelProductStatement := by
  intro d e q _ h k χ ψ
  refine ⟨?_, ?_, ?_⟩
  · rw [DirichletCharacter.mul, map_mul, ← χ.changeLevel_trans, ← ψ.changeLevel_trans]
  · intro a ha
    rw [MulChar.mul_apply, χ.changeLevel_eq_cast_of_dvd' h ha, ψ.changeLevel_eq_cast_of_dvd' k ha]
  · intro a ha
    exact ((changeLevel h χ * changeLevel k ψ : DirichletCharacter ℂ q).apply_eq_zero_iff a).2 ha

theorem levelOne : levelOneStatement := by
  intro χ
  rw [DirichletCharacter.level_one χ]
  refine ⟨isPrimitive_one_level_one, fun a => MulChar.one_apply ?_⟩
  rw [Subsingleton.elim a (1 : ZMod 1)]
  exact isUnit_one

private theorem prod_apply_units {ι : Type*} {q : ℕ}
    (f : ι → DirichletCharacter ℂ q) (s : Finset ι) (x : (ZMod q)ˣ) :
    (∏ i ∈ s, f i) (x : ZMod q) = ∏ i ∈ s, f i (x : ZMod q) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, MulChar.mul_apply, ih]

private theorem changeLevel_apply_unit {d q : ℕ} (h : d ∣ q)
    (χ : DirichletCharacter ℂ d) (x : (ZMod q)ˣ) :
    changeLevel h χ (x : ZMod q) = χ (ZMod.unitsMap h x) := by
  rw [changeLevel_eq_cast_of_dvd, ZMod.unitsMap_val]

private theorem coprimeFactorsOfProd {ι : Type*} [Fintype ι] (m : ι → ℕ)
    (hm : ∀ i, 0 < m i) (hc : Pairwise (Function.onFun Nat.Coprime m))
    (q : ℕ) (hq : q = ∏ i, m i) (χ : DirichletCharacter ℂ q)
    (hd : ∀ i, m i ∣ q) :
    ∃! ψ : (i : ι) → DirichletCharacter ℂ (m i),
      ∀ x : (ZMod q)ˣ, χ (x : ZMod q) = ∏ i, ψ i (ZMod.unitsMap (hd i) x) := by
  subst q
  classical
  have : NeZero (∏ i, m i) := ⟨(Finset.prod_pos fun i _ => hm i).ne'⟩
  obtain ⟨e, eu, he, heu⟩ := LocalUniformity.Congruences.chineseRemainder m hm hc
  have hcoord (x : (ZMod (∏ i, m i))ˣ) (i : ι) : eu x i = ZMod.unitsMap (hd i) x := by
    apply Units.ext
    rw [heu, ZMod.unitsMap_val]
    generalize hx : (x : ZMod (∏ i, m i)) = b
    obtain ⟨n, hn⟩ := ZMod.intCast_surjective b
    rw [← hn, he, ZMod.cast_intCast (hd i)]
  let f : (∀ i, (ZMod (m i))ˣ) →* ℂˣ := χ.toUnitHom.comp eu.symm.toMonoidHom
  let ψ (i : ι) : DirichletCharacter ℂ (m i) :=
    MulChar.ofUnitHom (f.comp (MonoidHom.mulSingle (fun j => (ZMod (m j))ˣ) i))
  have hlocal (i : ι) (a : (ZMod (m i))ˣ) : ψ i a = ↑(f (Pi.mulSingle i a)) := by
    exact MulChar.equivToUnitHom_symm_coe _ _
  have hfactor (x : (ZMod (∏ i, m i))ˣ) :
      χ (x : ZMod (∏ i, m i)) = ∏ i, ψ i (ZMod.unitsMap (hd i) x) := by
    simp_rw [← hcoord, hlocal]
    have hdecomp : (∏ i, Pi.mulSingle i (eu x i)) = eu x := by
      ext j
      simp only [Finset.prod_apply, Fintype.prod_pi_mulSingle]
    change _ = ∏ i, (Units.coeHom ℂ) (f (Pi.mulSingle i (eu x i)))
    rw [← map_prod, ← map_prod, hdecomp]
    simp [f]
  refine ⟨ψ, hfactor, ?_⟩
  · intro ψ' hψ'
    funext i
    apply MulChar.ext
    intro a
    let y : ∀ j, (ZMod (m j))ˣ := Pi.mulSingle i a
    let x := eu.symm y
    have hx (j : ι) : ZMod.unitsMap (hd j) x = y j := by
      change ZMod.unitsMap (hd j) (eu.symm y) = y j
      rw [← hcoord, MulEquiv.apply_symm_apply]
    have isolate (g : (j : ι) → DirichletCharacter ℂ (m j)) :
        (∏ j, g j (ZMod.unitsMap (hd j) x)) = g i a := by
      simp_rw [hx]
      rw [Finset.prod_eq_single i]
      · simp [y]
      · intro j _ hj
        simp [y, Pi.mulSingle_eq_of_ne hj]
      · simp
    exact (isolate ψ').symm.trans ((hψ' x).symm.trans ((hfactor x).trans (isolate ψ)))

private theorem primitiveCoprimeFactors {ι : Type*} [Fintype ι] (m : ι → ℕ)
    (hm : ∀ i, 0 < m i) (q : ℕ) (hq : q = ∏ i, m i) (χ : DirichletCharacter ℂ q)
    (hd : ∀ i, m i ∣ q) (ψ : (i : ι) → DirichletCharacter ℂ (m i))
    (hfactor : ∀ x : (ZMod q)ˣ, χ (x : ZMod q) = ∏ i, ψ i (ZMod.unitsMap (hd i) x))
    (hprim : χ.IsPrimitive) : ∀ i, (ψ i).IsPrimitive := by
  subst q
  have : NeZero (∏ i, m i) := ⟨(Finset.prod_pos fun i _ => hm i).ne'⟩
  let d (i : ι) := (ψ i).conductor
  let D := ∏ i, d i
  have hD : D ∣ ∏ i, m i := Finset.prod_dvd_prod_of_dvd _ _ fun i _ =>
    (ψ i).conductor_dvd_level
  have hdD (i : ι) : d i ∣ D := Finset.dvd_prod_of_mem d (Finset.mem_univ i)
  have hχ : χ.FactorsThrough D := by
    refine ⟨hD, ∏ i, changeLevel (hdD i) (ψ i).primitiveCharacter, ?_⟩
    rw [map_prod]
    have hh (i : ι) :
        changeLevel hD (changeLevel (hdD i) (ψ i).primitiveCharacter) =
          changeLevel (hd i) (ψ i) := by
      rw [← changeLevel_trans, changeLevel_trans _ (ψ i).conductor_dvd_level (hd i),
        changeLevel_primitiveCharacter]
    simp_rw [hh]
    apply MulChar.ext
    intro x
    rw [hfactor, prod_apply_units]
    apply Finset.prod_congr rfl
    intro i _
    rw [changeLevel_apply_unit]
  have hqD : (∏ i, m i) ∣ D := hprim ▸ χ.conductor_dvd_of_mem_conductorSet hχ
  have heq := Nat.dvd_antisymm hD hqD
  have hle (i : ι) : d i ≤ m i :=
    Nat.le_of_dvd (hm i) (ψ i).conductor_dvd_level
  intro i
  refine (hle i).antisymm ?_
  by_contra! hlt
  have hpos (j : ι) : 0 < d j := by
    have : NeZero (m j) := ⟨(hm j).ne'⟩
    exact Nat.pos_of_ne_zero (ψ j).conductor_ne_zero
  have hlt' : D < ∏ j, m j :=
    Finset.prod_lt_prod₀ (fun j _ => hpos j) (fun j _ => hle j)
      ⟨i, Finset.mem_univ i, hlt⟩
  exact hlt'.ne heq

private theorem prod_gcd_eq_of_dvd {ι : Type*} [Fintype ι] (m : ι → ℕ)
    (hc : Pairwise (Function.onFun Nat.Coprime m)) (d : ℕ)
    (hd : d ∣ ∏ i, m i) : d = ∏ i, Nat.gcd d (m i) := by
  have hg : Pairwise (Function.onFun Nat.Coprime fun i => Nat.gcd d (m i)) :=
    fun i j hij => (hc hij).gcd_both d d
  refine Nat.dvd_antisymm ?_ ?_
  · have aux (s : Finset ι) : Nat.gcd d (∏ i ∈ s, m i) ∣ ∏ i ∈ s, Nat.gcd d (m i) := by
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert i s hi ih =>
        simp only [Finset.prod_insert hi]
        exact (gcd_mul_dvd_mul_gcd d (m i) (∏ j ∈ s, m j)).trans (Nat.mul_dvd_mul dvd_rfl ih)
    simpa only [Nat.gcd_eq_left hd] using aux Finset.univ
  · rw [← Finset.lcm_eq_prod (fun i _ j _ hij => hg hij)]
    exact Finset.lcm_dvd fun i _ => Nat.gcd_dvd_left d (m i)

private theorem coprimeFactorsWithConductor {ι : Type*} [Fintype ι] (m : ι → ℕ)
    (hm : ∀ i, 0 < m i) (hc : Pairwise (Function.onFun Nat.Coprime m))
    (q : ℕ) (hq : q = ∏ i, m i) (χ : DirichletCharacter ℂ q) (hd : ∀ i, m i ∣ q) :
    ∃! ψ : (i : ι) → DirichletCharacter ℂ (m i),
      (∀ x : (ZMod q)ˣ, χ (x : ZMod q) = ∏ i, ψ i (ZMod.unitsMap (hd i) x)) ∧
      χ.conductor = ∏ i, (ψ i).conductor ∧
      (χ.IsPrimitive → ∀ i, (ψ i).IsPrimitive) := by
  have : NeZero q := ⟨hq.symm ▸ (Finset.prod_pos fun i _ => hm i).ne'⟩
  let d := χ.conductor
  let g (i : ι) := Nat.gcd d (m i)
  have hg (i : ι) : 0 < g i := Nat.gcd_pos_of_pos_right d (hm i)
  have hgc : Pairwise (Function.onFun Nat.Coprime g) := fun i j hij => (hc hij).gcd_both d d
  have hgd : d = ∏ i, g i :=
    prod_gcd_eq_of_dvd m hc d (hq ▸ χ.conductor_dvd_level)
  have hgdiv (i : ι) : g i ∣ d := Nat.gcd_dvd_left d (m i)
  obtain ⟨ψ, hψ, huniq⟩ := coprimeFactorsOfProd m hm hc q hq χ hd
  obtain ⟨φ, hφ, _⟩ :=
    coprimeFactorsOfProd g hg hgc d hgd χ.primitiveCharacter hgdiv
  -- Factor the primitive inducing character at the gcd of its level with each modulus.
  have hφprim := primitiveCoprimeFactors g hg d hgd χ.primitiveCharacter hgdiv φ hφ
    χ.primitiveCharacter_isPrimitive
  let θ (i : ι) := changeLevel (Nat.gcd_dvd_right d (m i)) (φ i)
  have hθ (x : (ZMod q)ˣ) :
      χ (x : ZMod q) = ∏ i, θ i (ZMod.unitsMap (hd i) x) := by
    calc
      χ (x : ZMod q) = (changeLevel χ.conductor_dvd_level χ.primitiveCharacter) x :=
        congrArg (fun η : DirichletCharacter ℂ q => η (x : ZMod q))
          χ.changeLevel_primitiveCharacter.symm
      _ = χ.primitiveCharacter (ZMod.unitsMap χ.conductor_dvd_level x) :=
        changeLevel_apply_unit _ _ _
      _ = _ := (hφ _).trans (Finset.prod_congr rfl fun i _ => by
        rw [show θ i (ZMod.unitsMap (hd i) x) =
            φ i (ZMod.unitsMap (Nat.gcd_dvd_right d (m i)) (ZMod.unitsMap (hd i) x))
          from changeLevel_apply_unit _ _ _]
        congr 2
        change ((ZMod.unitsMap (hgdiv i)).comp (ZMod.unitsMap χ.conductor_dvd_level)) x =
          ((ZMod.unitsMap (Nat.gcd_dvd_right d (m i))).comp (ZMod.unitsMap (hd i))) x
        rw [ZMod.unitsMap_comp, ZMod.unitsMap_comp])
  refine ⟨ψ, ⟨hψ, ?_, primitiveCoprimeFactors m hm q hq χ hd ψ hψ⟩, fun ζ hζ => huniq ζ hζ.1⟩
  rw [← huniq θ hθ]
  refine hgd.trans (Finset.prod_congr rfl fun i _ => ?_)
  have : NeZero (m i) := ⟨(hm i).ne'⟩
  exact (hφprim i).symm.trans ((φ i).conductor_changeLevel _).symm

theorem coprimeFactors : coprimeFactorsStatement.{u} := by
  intro ι _ m hm hc χ
  exact coprimeFactorsWithConductor m hm hc _ rfl χ _

theorem primePowerFactors : primePowerFactorsStatement := by
  intro q _ χ
  exact coprimeFactorsWithConductor (fun p : q.primeFactors => (p : ℕ) ^ q.factorization p)
    (fun p => pow_pos (Nat.prime_of_mem_primeFactors p.2).pos _)
    Nat.pairwise_coprime_pow_primeFactors_factorization q
    (Nat.prod_primeFactors_coe_pow_factorization (NeZero.ne q)) χ (fun p => Nat.ordProj_dvd q p)

theorem totient : totientStatement := by
  intro q _
  exact ZMod.card_units_eq_totient q

theorem vonMangoldt : vonMangoldtStatement := by
  constructor
  · intro p k hp hk
    rw [ArithmeticFunction.vonMangoldt_apply_pow hk.ne',
      ArithmeticFunction.vonMangoldt_apply_prime hp]
  · intro n hn
    exact ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr (mt (isPrimePow_nat_iff n).mp hn)

end LocalUniformity.Chars
