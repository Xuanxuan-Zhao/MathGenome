import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_C05_02
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C05_02_Split
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C05_01

namespace JointGeometry.Berlekamp

open Polynomial
open Specs.GEO02.UnitDivision Specs.GEO02.Xgcd
open Specs.JointGeometry.Berlekamp.Factorization

universe u
variable {K : Type u} [Field K] {E : EffectiveField K} {o : StorageOrder 1}

abbrev computeSquarefree := @factorSquarefree
abbrev computeWithMultiplicity := @factorWithMultiplicity

theorem factor_count : Specs.JointGeometry.Berlekamp.finrankFixedSpace.{u} :=
  fun {_} _ _ {_} => finrank_fixedSpace

theorem unit_fixed_space : Specs.JointGeometry.Berlekamp.fixedSpaceOne.{u} :=
  fun {_} _ _ => fixedSpace_one

local notation "P" => denote (F := E)
local notation "V" => Valid (F := E) o
local notation "D" => Specs.GEO02.Arithmetic.natDegree

private theorem coded_degree {f : CodedPolynomial E} (hf : V f) :
    D (storage f) = (P f).natDegree :=
  (GEO02.Arithmetic.univariateDegreeExact E.toEffectiveRing o _ hf).1

private theorem mapM_eq_some_map {A B : Type*} (run : A → Option B) (output : A → B)
    (xs : List A) (h : ∀ x ∈ xs, run x = some (output x)) :
    xs.mapM run = some (xs.map output) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.mapM_cons, h x (by simp), ih (fun a ha => h a (by simp [ha]))]
    rfl

private theorem prod_flatMap {A B M : Type*} [Monoid M] (output : A → List B)
    (value : B → M) (xs : List A) :
    ((xs.flatMap output).map value).prod =
      (xs.map fun a => ((output a).map value).prod).prod := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.flatMap_cons, List.map_append, List.prod_append, List.map_cons,
      List.prod_cons, ih]

private theorem nodup_of_squarefree_prod {M : Type*} [CommMonoid M] (xs : List M)
    (hs : Squarefree xs.prod) (hu : ∀ x ∈ xs, ¬ IsUnit x) : xs.Nodup := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.prod_cons] at hs
    refine List.nodup_cons.mpr ⟨?_, ih hs.of_mul_right (fun y hy => hu y (by simp [hy]))⟩
    intro hx
    exact hu x (by simp) (hs x (mul_dvd_mul_left x (List.dvd_prod hx)))

private theorem prime_dvd_prod {M : Type*} [CommMonoidWithZero M] {x : M} (hx : Prime x)
    (xs : List M) : x ∣ xs.prod ↔ ∃ y ∈ xs, x ∣ y := by
  induction xs with
  | nil => simp [hx.not_dvd_one]
  | cons y ys ih => simp [hx.dvd_mul, ih]

variable [Fintype K]

theorem factor_unit : unitExact.{u} := by
  intro K _ _ E o S f hv h
  have hd : D (storage f) = 0 := by rw [coded_degree hv, h, natDegree_one]
  simp [factorSquarefree, factorFuel, hd]

private theorem factorFuel_correct (S : ScalarEnumeration E.toScalarCoding)
    (fuel : ℕ) (f : CodedPolynomial E) (hv : V f) (hm : (P f).Monic)
    (hs : Squarefree (P f)) (hb : (P f).natDegree < fuel) :
    ∃ out, factorFuel E o S fuel f = some out ∧
      (∀ g ∈ out, V g ∧ (P g).Monic ∧ Irreducible (P g) ∧
        Module.finrank K (fixedSpace (P g)) = 1) ∧ (out.map P).prod = P f := by
  induction fuel generalizing f with
  | zero => omega
  | succ fuel ih =>
    rw [factorFuel]
    by_cases hdeg : D (storage f) = 0
    · have hf := hm.natDegree_eq_zero.mp ((coded_degree hv).symm.trans hdeg)
      exact ⟨[], ite_eq_left hdeg, by simp, by simpa using hf.symm⟩
    · rw [ite_eq_right hdeg]
      have hpos : 0 < (P f).natDegree := by rw [← coded_degree hv]; omega
      have hsplit := splitStep_exact E o S f hv hm hs hpos
      cases he : splitStep E o S f with
      | none =>
        rw [he] at hsplit
        exact ⟨[f], rfl, by simpa using ⟨hv, hm, hsplit⟩, by simp⟩
      | some s =>
        rcases s with ⟨p, pieces⟩
        rw [he] at hsplit
        obtain ⟨_, _, _, hvalid, _, _, hprod, _, hpiece⟩ := hsplit
        let output := fun g => (factorFuel E o S fuel g).getD []
        have hcorrect (g) (hg : g ∈ pieces) :
            factorFuel E o S fuel g = some (output g) ∧
            (∀ t ∈ output g, V t ∧ (P t).Monic ∧ Irreducible (P t) ∧
              Module.finrank K (fixedSpace (P t)) = 1) ∧ ((output g).map P).prod = P g := by
          have ⟨hm', hs', _, hd⟩ := hpiece (P g) (List.mem_map_of_mem hg)
          have ⟨out, hout, hgood, hproduct⟩ := ih g (hvalid g hg) hm' hs' (by omega)
          simpa [output, hout] using And.intro hgood hproduct
        refine ⟨pieces.flatMap output, ?_, ?_, ?_⟩
        · change ((pieces.mapM (factorFuel E o S fuel)).map List.flatten) = _
          rw [mapM_eq_some_map _ output _ (fun g hg => (hcorrect g hg).1)]
          rfl
        · intro t ht
          obtain ⟨g, hg, ht⟩ := List.mem_flatMap.mp ht
          exact (hcorrect g hg).2.1 t ht
        · rw [prod_flatMap, ← hprod]
          congr 1
          exact List.map_congr_left fun g hg => (hcorrect g hg).2.2

theorem factor_squarefree_exact : squarefreeExact.{u} := by
  intro K _ _ E o S f hv hm hs
  obtain ⟨out, hout, hgood, hprod⟩ := factorFuel_correct S (D (storage f) + 1) f hv hm hs
    (by rw [coded_degree hv]; omega)
  have hirr (g : K[X]) (hg : g ∈ out.map (denote (F := E))) : g.Monic ∧ Irreducible g := by
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hg
    exact ⟨(hgood t ht).2.1, (hgood t ht).2.2.1⟩
  refine ⟨out, hout, hgood, hprod, nodup_of_squarefree_prod _ (hprod.symm ▸ hs)
    (fun g hg => (hirr g hg).2.not_isUnit), ?_⟩
  intro g
  rw [mem_factors hm]
  constructor
  · intro hg
    exact ⟨(hirr g hg).2, (hirr g hg).1, hprod ▸ List.dvd_prod hg⟩
  · rintro ⟨hi, hmon, hd⟩
    obtain ⟨t, ht, hgt⟩ := (prime_dvd_prod hi.prime _).mp (hprod.symm ▸ hd)
    rwa [eq_of_monic_of_associated hmon (hirr t ht).1
      (hi.associated_of_dvd (hirr t ht).2 hgt)]

omit [Fintype K] in
private theorem weighted_emultiplicity {g : K[X]} (hi : Irreducible g) (hm : g.Monic)
    (ps : List (K[X] × ℕ)) (hnd : (ps.map Prod.fst).Nodup)
    (hgood : ∀ x ∈ ps, x.1.Monic ∧ Irreducible x.1) :
    let e := emultiplicity g (ps.map (fun (h, n) => h ^ n)).prod
    (∀ n, (g, n) ∈ ps → e = n) ∧ (g ∉ ps.map Prod.fst → e = 0) := by
  induction ps with
  | nil => simp [emultiplicity_of_one_right hi.not_isUnit]
  | cons x ps ih =>
    rcases x with ⟨h, k⟩
    have ⟨hnot, htail⟩ := List.nodup_cons.mp hnd
    have ⟨ht, habs⟩ := ih htail (fun x hx => hgood x (List.mem_cons_of_mem _ hx))
    have ⟨hmon, hirr⟩ := hgood (h, k) (by simp)
    simp only [List.map_cons, List.prod_cons, emultiplicity_mul hi.prime]
    by_cases he : g = h
    · subst h
      rw [emultiplicity_pow_self_of_prime hi.prime, habs hnot, add_zero]
      refine ⟨?_, fun hn => (hn (by simp)).elim⟩
      intro n hn
      rcases List.mem_cons.mp hn with hh | hh
      · rw [Prod.mk.inj hh |>.2]
      · exact (hnot (List.mem_map_of_mem (f := Prod.fst) (a := (g, n)) hh)).elim
    · have hzero : emultiplicity g (h ^ k) = 0 :=
        emultiplicity_eq_zero.mpr (fun hd => he (eq_of_monic_of_associated hm hmon
          (hi.associated_of_dvd hirr (hi.prime.dvd_of_dvd_pow hd))))
      rw [hzero, zero_add]
      refine ⟨?_, fun hn => habs (fun hg => hn (List.mem_cons_of_mem _ hg))⟩
      intro n hn
      rcases List.mem_cons.mp hn with hh | hh
      · exact (he (Prod.mk.inj hh).1).elim
      · exact ht n hh

theorem factor_with_multiplicity_exact : multiplicityExact.{u} := by
  intro K _ _ E o S p _ f hv hm
  let parts := Specs.GEO02.SquareFree.decompose E o S p f
  let sem := denote (F := E)
  obtain ⟨hparts, hcop, _, hprod⟩ := GEO02.SquareFree.decomposeExact E o S p f hv hm
  let leaves := fun j => (factorSquarefree E o S (parts.factor j)).getD []
  have hc (j : ℕ) :
      factorSquarefree E o S (parts.factor j) = some (leaves j) ∧
      (∀ g ∈ leaves j, Valid (F := E) o g ∧ (sem g).Monic ∧ Irreducible (sem g)) ∧
      ((leaves j).map sem).prod = sem (parts.factor j) ∧ ((leaves j).map sem).Nodup := by
    obtain ⟨out, hout, hgood, hprod', hnd, _⟩ :=
      factor_squarefree_exact E o S (parts.factor j) (hparts j).1 (hparts j).2.1 (hparts j).2.2
    have hl : leaves j = out := by simp [leaves, hout]
    rw [hl]
    exact ⟨hout, fun g hg => ⟨(hgood g hg).1, (hgood g hg).2.1, (hgood g hg).2.2.1⟩, hprod', hnd⟩
  let tagged := fun j => (leaves j).map fun g => (g, j + 1)
  let indices := List.range parts.bound
  let out := indices.flatMap tagged
  have hrun : factorWithMultiplicity E o S p f = some out := by
    unfold factorWithMultiplicity
    change (indices.mapM (fun j => do
      let gs ← factorSquarefree E o S (parts.factor j)
      pure (gs.map fun g => (g, j + 1)))) >>= (fun lists => some lists.flatten) = _
    rw [mapM_eq_some_map _ tagged _ (fun j _ => by rw [(hc j).1]; rfl)]
    rfl
  have hgood (x : CodedPolynomial E × ℕ) (hx : x ∈ out) :
      Valid (F := E) o x.1 ∧ (sem x.1).Monic ∧ Irreducible (sem x.1) ∧ 0 < x.2 := by
    obtain ⟨j, _, hj⟩ := List.mem_flatMap.mp hx
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hj
    exact ⟨((hc j).2.1 g hg).1, ((hc j).2.1 g hg).2.1, ((hc j).2.1 g hg).2.2, by omega⟩
  let ps := out.map fun (g, n) => (sem g, n)
  have hp : (ps.map (fun (g, n) => g ^ n)).prod = sem f := by
    change ((out.map _).map _).prod = sem f
    rw [List.map_map, prod_flatMap]
    have hblock (j : ℕ) : ((tagged j).map fun x => (sem x.1) ^ x.2).prod =
        sem (parts.factor j) ^ (j + 1) := by
      change (((leaves j).map _).map _).prod = _
      rw [List.map_map]
      exact (List.prod_map_hom (leaves j) sem (powMonoidHom (j + 1))).trans
        (congrArg (fun a => a ^ (j + 1)) (hc j).2.2.1)
    have hrange : indices.toFinset = Finset.range parts.bound := by
      ext j
      simp [indices]
    calc
      _ = (indices.map fun j => sem (parts.factor j) ^ (j + 1)).prod :=
        congrArg List.prod (List.map_congr_left fun j _ => hblock j)
      _ = ∏ j ∈ Finset.range parts.bound, sem (parts.factor j) ^ (j + 1) := by
        rw [← hrange, List.prod_toFinset _ List.nodup_range]
      _ = sem f := hprod.symm
  have hnodup : (ps.map Prod.fst).Nodup := by
    have hmap :
        ps.map Prod.fst = indices.flatMap (fun j => (leaves j).map sem) := by
      simp [ps, out, List.map_flatMap, tagged, List.map_map, Function.comp_def]
    rw [hmap]
    apply List.pairwise_flatMap.mpr
    refine ⟨fun j _ => (hc j).2.2.2, List.nodup_range.imp ?_⟩
    intro i j hij g hg h hh hgh
    subst h
    have hdi : g ∣ sem (parts.factor i) := (hc i).2.2.1 ▸ List.dvd_prod hg
    have hdj : g ∣ sem (parts.factor j) := (hc j).2.2.1 ▸ List.dvd_prod hh
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hg
    exact ((hc i).2.1 x hx).2.2.not_isUnit ((hcop i j hij).isUnit_of_dvd' hdi hdj)
  have hsem (x : K[X] × ℕ) (hx : x ∈ ps) :
      x.1.Monic ∧ Irreducible x.1 ∧ 0 < x.2 := by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact (hgood y hy).2
  refine ⟨out, hrun, hgood, hp, hnodup, ?_⟩
  intro g m
  change (g, m) ∈ ps ↔ g ∈ factors (sem f) ∧ m = multiplicity g (sem f)
  rw [mem_factors hm]
  have hcounts (hi : Irreducible g) (hg : g.Monic) :
      (∀ n, (g, n) ∈ ps → emultiplicity g (sem f) = n) ∧
        (g ∉ ps.map Prod.fst → emultiplicity g (sem f) = 0) := by
    simpa only [hp] using weighted_emultiplicity hi hg ps hnodup (fun x hx =>
      ⟨(hsem x hx).1, (hsem x hx).2.1⟩)
  constructor
  · intro h
    obtain ⟨hg, hi, hmpos⟩ := hsem (g, m) h
    have hcount := (hcounts hi hg).1 m h
    exact ⟨⟨hi, hg, dvd_of_emultiplicity_pos (by rw [hcount]; exact_mod_cast hmpos)⟩,
      (multiplicity_eq_of_emultiplicity_eq_some hcount).symm⟩
  · rintro ⟨⟨hi, hg, hd⟩, rfl⟩
    have hmem : g ∈ ps.map Prod.fst := by
      by_contra hn
      have hpos := dvd_iff_emultiplicity_pos.mpr hd
      rw [(hcounts hi hg).2 hn] at hpos
      exact lt_irrefl _ hpos
    obtain ⟨⟨g', n⟩, hn, he⟩ := List.mem_map.mp hmem
    change g' = g at he
    subst g'
    have hcount := multiplicity_eq_of_emultiplicity_eq_some ((hcounts hi hg).1 n hn)
    rwa [hcount]

end JointGeometry.Berlekamp
