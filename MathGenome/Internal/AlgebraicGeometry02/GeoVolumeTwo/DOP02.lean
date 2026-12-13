import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.DopGood
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.DopGrowth
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.DopDelta
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.DOP02

noncomputable section
open AlgebraicGeometry CategoryTheory
namespace GeoVolumeTwo.DOP02
open GeoVolumeTwo.Differential DOP01 DopParts DopDelta
universe u
set_option backward.isDefEq.respectTransparency false

theorem filtrationAndSupport : Specs.GeoVolumeTwo.DOP02.filtrationAndSupport.{u} :=
  ⟨DopGood.existence, DopGood.comparison, DopGood.support⟩

theorem bernstein : Specs.GeoVolumeTwo.DOP02.bernstein.{u} :=
  by
    refine ⟨DopGrowth.bound, ?_⟩
    intro n M _ _ _ _ _ _
    obtain ⟨V,hf,hv,ht⟩ := DopGrowth.generatingSpace (M := M) n
    exact ⟨_, (DopGrowth.embedding n M V hf hv ht).1⟩

theorem structureSheaf : Specs.GeoVolumeTwo.DOP02.structureSheaf.{u} := by
  refine ⟨structureGraded, structureCoherence, ?_⟩
  intro X sm K _
  ext p
  constructor
  · rintro ⟨U,hU,j,s,hs,survives⟩ V hv i hi P hp
    let k : U ⊓ V ≤ V := inf_le_right
    have h : p.x ∈ U ⊓ V := ⟨hU,hv⟩
    rw [← p.natural k h i P hp]
    have hr : orderLE i (res k P) := fRes k hp
    apply survives _ inf_le_left h i _ hr
    exact ((structureGraded X sm).2 _).2.2.2.2.2.2 i j _ hr _
      ((structureCoherence X sm U).2.1 _ inf_le_left j s hs) |>.2 hi
  · intro hz
    refine ⟨⊤,trivial,0,1,by simp [structureStep],?_⟩
    intro V k hv i P hp hkill
    rcases lt_trichotomy i 0 with hi | rfl | hi
    · rw [negative hp hi]
      exact p.lower hv _ _ (fZero _)
    · simp [structureStep] at hkill
      have e := (structureCoherence X sm V).1 P hp
      rw [hkill] at e
      rw [e]
      apply p.lower
      apply ((filtration X sm V).1 _).2
      ext W s
      simp [mult]
      exact zero_mul s
    · exact hz V hv i hi P hp

variable {n : ℕ}

lemma coordVac {a : Fin n → ℕ} (ha : a ≠ 0) :
    powerWord coord a • vacuum n = 0 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp ha
  obtain ⟨b,rfl⟩ := dec_exists hi
  clear hi ha
  rw [powerInc xx, (show Commute (coord i) (powerWord coord b) from by
    induction b using exp_ind with
    | hz => rw [powerZero]; exact Commute.one_right _
    | hs a j ih => rw [powerInc xx]; exact (xx i j).mul_right ih).eq,
    mul_smul,killVac,smul_zero]

open MvPolynomial in
lemma vacuumCoeff (a : Exponents n) (b : Fin n → ℕ) :
    (evDelta n (liftMonomial a • vacuum n)).coeff (Finsupp.equivFunOnFinite.symm b) =
      if a = (0,b) then 1 else 0 := by
  obtain ⟨x,y⟩ := a
  simp only [liftMonomial,mul_smul,Prod.mk.injEq]
  by_cases hx : x = 0
  · subst x
    rw [powerZero,one_smul,evPowerD,polyBasis,Module.Basis.reindex_apply,
      coe_basisMonomials,coeff_monomial]
    simp
  · simp [coordVac hx,hx]

lemma pureCoeff (t : ℤ) (S : Finset (Exponents n)) (c : Exponents n → ℂ)
    (degreeEq : ∀ a ∈ S, (total a.2 : ℤ) = t)
    (kills : ∀ j, ∀ s ∈ filtrationD n j,
      (∑ a ∈ S, c a • liftMonomial a) • s ∈ filtrationD n (t+j-1))
    (b : Fin n → ℕ) (hb : (0,b) ∈ S) : c (0,b) = 0 := by
  have h := kills 0 _ (vacMem n)
  have deg : (total b : ℤ) = t := degreeEq _ hb
  have hw : t+0-1 < ∑ i, ((Finsupp.equivFunOnFinite.symm b) i : ℤ) := by
    rw [← deg]
    simp [total]
  have e := h _ hw
  rw [Finset.sum_smul,map_sum,MvPolynomial.coeff_sum] at e
  simpa [smul_assoc,map_smul,MvPolynomial.coeff_smul,vacuumCoeff,hb] using e

theorem delta : Specs.GeoVolumeTwo.DOP02.delta.{u} := by
  refine ⟨deltaGraded,fun n => ⟨filtrationD n,goodD n,generated,?_⟩⟩
  intro K _ φ
  ext z
  constructor
  · intro hz
    change z.1 = 0
    funext i
    have h := hz 0 {(inc 0 i,0)} (fun _ => 1) (by simp [total]) (by
      intro j s hs
      simpa [liftMonomial,powerInc xx,powerZero] using lowerX i j s hs)
    simpa [inc,pow_ite] using h
  · intro hz t S c he hk
    change z.1 = 0 at hz
    apply Finset.sum_eq_zero
    rintro ⟨x,b⟩ hb
    by_cases hx : x = 0
    · subst x
      simp [pureCoeff t S c he hk b hb]
    · obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
      have zero : (∏ j, z.1 j ^ x j) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hz]; exact zero_pow hi)
      simp [zero]

end GeoVolumeTwo.DOP02
