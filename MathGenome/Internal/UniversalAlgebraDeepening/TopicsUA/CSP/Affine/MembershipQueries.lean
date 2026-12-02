import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Affine.MembershipQueries
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Affine.Basic
import Mathlib.Data.List.Nodup
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.GroupWithZero.Action.Pi
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions

namespace TopicsUA.CSP.Affine

open MembershipQuerySpec
open scoped BigOperators

namespace MembershipQuery

variable {P : PrimeSpace}

private theorem run_collect {α β : Type} (oracle : P.Point → Bool)
    (point : α → P.Point) (answer : Bool) (entries : List α)
    (next : List α → Program P β) :
    (collect point answer entries next).run oracle =
      let r := (next (entries.filter fun a => oracle (point a) == answer)).run oracle
      (r.1, r.2 + entries.length) := by
  induction entries generalizing next with
  | nil => simp [collect]
  | cons a rest ih =>
    simp only [collect, Program.run, ih, List.filter_cons, List.length_cons, Nat.add_assoc]

private theorem mem_coordinates (c : P.Coordinate) : c ∈ coordinates P := by
  obtain ⟨p, i⟩ := c
  exact List.mem_flatMap.mpr ⟨p, by simp, List.mem_map_of_mem (by simp)⟩

private theorem coordinates_nodup (P : PrimeSpace) : (coordinates P).Nodup := by
  unfold coordinates
  apply List.nodup_flatMap.mpr
  refine ⟨?_, (Finset.sort_nodup _ _).imp ?_⟩
  · intro p _
    apply (List.nodup_finRange _).map
    intro i j h
    injection h
  · intro p q hpq c hc hd
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hc
    obtain ⟨j, _, hj⟩ := List.mem_map.mp hd
    exact hpq (congrArg Sigma.fst hj).symm

private theorem mem_scalars (p : P.primes) (a : P.Scalar p) : a ∈ scalars P p :=
  List.mem_map.mpr ⟨⟨a.val, ZMod.val_lt a⟩, by simp, ZMod.natCast_zmod_val a⟩

private theorem scalars_nodup (p : P.primes) : (scalars P p).Nodup := by
  apply (List.nodup_finRange _).map
  intro a b e
  apply Fin.ext
  simpa only [ZMod.val_natCast_of_lt a.isLt, ZMod.val_natCast_of_lt b.isLt] using
    congrArg ZMod.val e

private theorem mem_moves (t : P.Point) (c : P.Coordinate) (x : P.Point) :
    (c, x) ∈ moves t ↔ ∃ a : P.Scalar c.1, a ≠ t c.1 c.2 ∧ x = replace t c a := by
  constructor
  · intro h
    obtain ⟨d, _, hd⟩ := List.mem_flatMap.mp h
    obtain ⟨a, ha, e⟩ := List.mem_map.mp hd
    have dc : d = c := congrArg Prod.fst e
    subst d
    exact ⟨a, ((scalars_nodup c.1).mem_erase_iff.mp ha).1, (congrArg Prod.snd e).symm⟩
  · rintro ⟨a, ha, rfl⟩
    exact List.mem_flatMap.mpr ⟨c, mem_coordinates c, List.mem_map_of_mem
      ((scalars_nodup c.1).mem_erase_iff.mpr ⟨ha, mem_scalars c.1 a⟩)⟩

/-- Run the specified two-phase membership query procedure. -/
def recover (P : PrimeSpace) : Program P (Result P) := recoveryProgram P

private theorem moves_length (t : P.Point) :
    (moves t).length = ((coordinates P).map fun c => c.1.val - 1).sum := by
  simp only [moves, List.length_flatMap]
  congr 1
  apply List.map_congr_left
  intro c _
  rw [List.length_map, List.length_erase_of_mem (mem_scalars c.1 (t c.1 c.2))]
  simp [scalars]

private theorem length_add_moves (t : P.Point) :
    (coordinates P).length + (moves t).length = ∑ c : P.Coordinate, c.1.val := by
  classical
  rw [moves_length]
  have htot (l : List P.Coordinate) :
      l.length + (l.map fun c => c.1.val - 1).sum = (l.map fun c => c.1.val).sum := by
    induction l with
    | nil => rfl
    | cons c l ih =>
      have hp := (P.isPrime c.1.val c.1.property).pos
      simp only [List.length_cons, List.map_cons, List.sum_cons]
      omega
  rw [htot]
  have hu : (coordinates P).toFinset = Finset.univ := by
    ext c
    simp [mem_coordinates]
  rw [← hu]
  exact (List.sum_toFinset _ (coordinates_nodup P)).symm

/-- The bound holds for every Boolean oracle and counts actual calls on its path. -/
theorem recover_query_bound (P : PrimeSpace) (oracle : P.Point → Bool) :
    ((recover P).run oracle).2 ≤ budget P := by
  unfold recover recoveryProgram
  rw [run_collect]
  cases (seeds P).filter (fun a => oracle (id a) == false) with
  | nil =>
    simp only [Program.run, zero_add, seeds, List.length_cons, List.length_map, budget]
    rw [Nat.add_comm (coordinates P).length 1]
    apply Nat.add_le_add_left
    have h := length_add_moves (0 : P.Point)
    omega
  | cons t rest =>
    rw [run_collect]
    simp only [Program.run, zero_add, seeds, List.length_cons, List.length_map, budget]
    have h := length_add_moves t
    omega

private theorem affine_equation {E : Set P.Point} (hE : BasicSpec.isAffineOfCodimension E 1) :
    ∃ (p : P.primes) (f : P.Block p →ₗ[P.Scalar p] P.Scalar p) (rhs : P.Scalar p),
      f ≠ 0 ∧ ∀ x : P.Point, x ∈ E ↔ f (x p) = rhs := by
  classical
  obtain ⟨A, rfl, hd⟩ := hE
  let loss (q : P.primes) := P.dimension q - Module.finrank (P.Scalar q) (A.direction q)
  change ∑ q, loss q = 1 at hd
  have hex : ∃ p, loss p ≠ 0 := by
    by_contra! h
    simp [h] at hd
  obtain ⟨p, hp⟩ := hex
  have hsplit := Finset.add_sum_erase (Finset.univ : Finset P.primes) loss (Finset.mem_univ p)
  rw [hd] at hsplit
  have hp1 : loss p = 1 := by omega
  have hother : ∀ q, q ≠ p → loss q = 0 := by
    have hz : ∑ q ∈ (Finset.univ : Finset P.primes).erase p, loss q = 0 := by omega
    intro q hq
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp hz q (by simp [hq])
  have hrank (q : P.primes) :
      Module.finrank (P.Scalar q) (P.Block q ⧸ A.direction q) +
        Module.finrank (P.Scalar q) (A.direction q) = P.dimension q := by
    simpa [Module.finrank_pi] using (A.direction q).finrank_quotient_add_finrank
  have hquot (q : P.primes) : Module.finrank (P.Scalar q) (P.Block q ⧸ A.direction q) = loss q := by
    have h := hrank q
    dsimp [loss]
    omega
  have htop (q : P.primes) (hq : q ≠ p) : A.direction q = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have h := hrank q
    rw [hquot q, hother q hq, zero_add] at h
    simpa [Module.finrank_pi] using h
  let L : (P.Block p ⧸ A.direction p) ≃ₗ[P.Scalar p] P.Scalar p :=
    LinearEquiv.ofFinrankEq _ _ (by rw [hquot, hp1, Module.finrank_self])
  let f := L.toLinearMap.comp (A.direction p).mkQ
  have hsurj : Function.Surjective f := L.surjective.comp (A.direction p).mkQ_surjective
  have hf : f ≠ 0 := by
    intro hz
    obtain ⟨a, ha⟩ := hsurj 1
    rw [hz, LinearMap.zero_apply] at ha
    exact zero_ne_one ha
  refine ⟨p, f, f (A.base p), hf, fun x => ?_⟩
  change (∀ q, x q - A.base q ∈ A.direction q) ↔ _
  have hmem : (∀ q, x q - A.base q ∈ A.direction q) ↔ x p - A.base p ∈ A.direction p := by
    refine ⟨fun h => h p, fun h q => ?_⟩
    by_cases hq : q = p
    · subst q
      exact h
    · rw [htop q hq]
      exact Submodule.mem_top
  rw [hmem, ← (A.direction p).ker_mkQ, LinearMap.mem_ker]
  change (A.direction p).mkQ (x p - A.base p) = 0 ↔
    L ((A.direction p).mkQ (x p)) = L ((A.direction p).mkQ (A.base p))
  rw [map_sub, sub_eq_zero, L.injective.eq_iff]

private theorem expand_linear (p : P.primes) (f : P.Block p →ₗ[P.Scalar p] P.Scalar p)
    (v : P.Block p) : f v = ∑ i, f (Pi.single i 1) * v i := by
  have hv : (∑ i, v i • (Pi.single i 1 : P.Block p)) = v := by
    funext i
    simpa only [Finset.sum_apply, ← Pi.single_smul', smul_eq_mul, mul_one] using
      (Fintype.sum_pi_single i v)
  conv_lhs => rw [← hv]
  simp only [map_sum, map_smul, smul_eq_mul, mul_comm]

private theorem exists_nonzero_coefficient (p : P.primes)
    (f : P.Block p →ₗ[P.Scalar p] P.Scalar p) (hf : f ≠ 0) :
    ∃ i, f (Pi.single i 1) ≠ 0 := by
  by_contra! h
  apply hf
  apply LinearMap.ext
  intro v
  rw [expand_linear p f v]
  simp [h]

private theorem replace_diff (t : P.Point) (p : P.primes) (i : Fin (P.dimension p)) (a : P.Scalar p) :
    replace t ⟨p, i⟩ a p - t p = Pi.single i (a - t p i) := by
  funext j
  by_cases h : j = i
  · subst j
    simp [replace]
  · simp [replace, Function.update_of_ne h, Pi.single_eq_of_ne h]

private theorem replace_other (t : P.Point) (c : P.Coordinate) (a : P.Scalar c.1) (p : P.primes)
    (h : p ≠ c.1) : replace t c a p = t p := Function.update_of_ne h _ _

private theorem normalized_equation {E : Set P.Point} (p : P.primes)
    (f : P.Block p →ₗ[P.Scalar p] P.Scalar p) (rhs : P.Scalar p) (hf : f ≠ 0)
    (he : ∀ x : P.Point, x ∈ E ↔ f (x p) = rhs) (t : P.Point) (ht : t ∉ E) :
    ∃ (g : P.Block p →ₗ[P.Scalar p] P.Scalar p),
      g ≠ 0 ∧ ∀ x : P.Point, x ∈ E ↔ g (x p - t p) = 1 := by
  let δ := rhs - f (t p)
  have hδ : δ ≠ 0 := sub_ne_zero.mpr (Ne.symm fun h => ht ((he t).mpr h))
  let g := δ⁻¹ • f
  have hg (v : P.Block p) : g v = δ⁻¹ * f v := by rfl
  refine ⟨g, ?_, fun x => ?_⟩
  · intro hz
    apply hf
    apply LinearMap.ext
    intro v
    have h := hg v
    rw [hz, LinearMap.zero_apply] at h
    simpa only [LinearMap.zero_apply] using
      (mul_eq_zero.mp h.symm).resolve_left (inv_ne_zero hδ)
  · rw [he, hg, map_sub, ← inv_mul_cancel₀ hδ, mul_right_inj' (inv_ne_zero hδ)]
    exact (sub_left_inj : f (x p) - f (t p) = rhs - f (t p) ↔ f (x p) = rhs).symm

private theorem mem_seeds_zero (P : PrimeSpace) : (0 : P.Point) ∈ seeds P := by
  simp [seeds]

private theorem mem_seeds_unit (c : P.Coordinate) : P.unit c ∈ seeds P := by
  exact List.mem_cons_of_mem _ (List.mem_map_of_mem (mem_coordinates c))

private theorem missing_seed {E : Set P.Point}
    (hE : E = ∅ ∨ BasicSpec.isAffineOfCodimension E 1) :
    ∃ x ∈ seeds P, x ∉ E := by
  rcases hE with rfl | hE
  · exact ⟨0, mem_seeds_zero P, Set.notMem_empty _⟩
  obtain ⟨p, f, rhs, hf, he⟩ := affine_equation hE
  by_cases hzero : (0 : P.Point) ∈ E
  · have hrhs : rhs = 0 := by simpa using ((he 0).mp hzero).symm
    obtain ⟨i, hi⟩ := exists_nonzero_coefficient p f hf
    let c : P.Coordinate := ⟨p, i⟩
    refine ⟨P.unit c, mem_seeds_unit c, fun h => hi ?_⟩
    simpa [c, PrimeSpace.unit, hrhs] using (he (P.unit c)).mp h
  · exact ⟨0, mem_seeds_zero P, hzero⟩

private theorem membership_after_replace {E : Set P.Point} (t : P.Point) (p : P.primes)
    (g : P.Block p →ₗ[P.Scalar p] P.Scalar p)
    (he : ∀ x : P.Point, x ∈ E ↔ g (x p - t p) = 1)
    (i : Fin (P.dimension p)) (a : P.Scalar p) :
    replace t ⟨p, i⟩ a ∈ E ↔ g (Pi.single i 1) * (a - t p i) = 1 := by
  have hs : (a - t p i) • (Pi.single i 1 : P.Block p) = Pi.single i (a - t p i) := by
    rw [← Pi.single_smul', smul_eq_mul, mul_one]
  rw [he, replace_diff, ← hs, map_smul, smul_eq_mul, mul_comm]

private theorem readEquation_correct_of_normal_form {E : Set P.Point}
    (oracle : P.Point → Bool) (horacle : ∀ x, oracle x = true ↔ x ∈ E) (t : P.Point)
    (p : P.primes) (g : P.Block p →ₗ[P.Scalar p] P.Scalar p) (hg : g ≠ 0)
    (he : ∀ x : P.Point, x ∈ E ↔ g (x p - t p) = 1) :
    Correct E (readEquation t ((moves t).filter fun entry => oracle entry.2 == true)) := by
  let hits := (moves t).filter fun entry => oracle entry.2 == true
  change Correct E (readEquation t hits)
  have hmem (c : P.Coordinate) (x : P.Point) :
      (c, x) ∈ hits ↔ (∃ a : P.Scalar c.1, a ≠ t c.1 c.2 ∧ x = replace t c a) ∧ x ∈ E := by
    simp [hits, mem_moves, horacle]
  have hprime (c : P.Coordinate) (x : P.Point) (hx : (c, x) ∈ hits) : c.1 = p := by
    obtain ⟨⟨a, _, rfl⟩, h⟩ := (hmem c x).mp hx
    by_contra hp
    have hh := (he _).mp h
    rw [replace_other t c a p (Ne.symm hp), sub_self, map_zero] at hh
    exact zero_ne_one hh
  have hhit (i : Fin (P.dimension p)) (hi : g (Pi.single i 1) ≠ 0) :
      ∃ x, ((⟨p, i⟩ : P.Coordinate), x) ∈ hits := by
    let a := t p i + (g (Pi.single i 1))⁻¹
    have hdiff : a - t p i = (g (Pi.single i 1))⁻¹ := add_sub_cancel_left _ _
    have ha : a ≠ t p i := sub_ne_zero.mp (hdiff ▸ inv_ne_zero hi)
    refine ⟨replace t ⟨p, i⟩ a, (hmem ⟨p, i⟩ _).mpr ⟨⟨a, ha, rfl⟩, ?_⟩⟩
    rw [membership_after_replace t p g he, hdiff, mul_inv_cancel₀ hi]
  have hcoeff (i : Fin (P.dimension p)) :
      readCoefficient t hits p i = g (Pi.single i 1) := by
    unfold readCoefficient
    cases hfind : hits.find? (fun entry => decide (entry.1 = ⟨p, i⟩)) with
    | none =>
      by_contra hi
      obtain ⟨x, hx⟩ := hhit i (Ne.symm hi)
      exact List.find?_eq_none.mp hfind _ hx (by simp)
    | some hit =>
      obtain ⟨c, x⟩ := hit
      have hdec := List.find?_some (p := fun entry : P.Coordinate × P.Point =>
        decide (entry.1 = ⟨p, i⟩)) hfind
      have hc : c = ⟨p, i⟩ := of_decide_eq_true hdec
      have hx := List.mem_of_find?_eq_some hfind
      subst c
      obtain ⟨⟨a, _, rfl⟩, h⟩ := (hmem ⟨p, i⟩ x).mp hx
      have eq := (membership_after_replace t p g he i a).mp h
      simpa [replace] using (eq_inv_of_mul_eq_one_left eq).symm
  obtain ⟨i, hi⟩ := exists_nonzero_coefficient p g hg
  obtain ⟨x, hx⟩ := hhit i hi
  cases hlist : hits with
  | nil => simp [hlist] at hx
  | cons hit rest =>
    have hh : hit ∈ hits := by rw [hlist]; exact List.mem_cons_self
    have hp : hit.1.1 = p := hprime hit.1 hit.2 hh
    simp only [readEquation]
    rw [hp, ← hlist]
    refine ⟨?_, ⟨i, fun hz => hi ((hcoeff i).symm.trans hz)⟩⟩
    ext y
    change (∑ j, readCoefficient t hits p j * (y p j - t p j) = 1) ↔ y ∈ E
    rw [he, expand_linear p g (y p - t p)]
    simp only [hcoeff, Pi.sub_apply]

/-- For the promised inputs, the returned equation has the original membership
set and a nonzero coefficient. An empty set is reported as empty. -/
theorem recover_correct (E : Set P.Point) (hE : E = ∅ ∨ BasicSpec.isAffineOfCodimension E 1)
    (oracle : P.Point → Bool) (horacle : ∀ x, oracle x = true ↔ x ∈ E) :
    Correct E ((recover P).run oracle).1 := by
  obtain ⟨x, hx, hneg⟩ := missing_seed hE
  have hfalse (y : P.Point) : (oracle y == false) = true ↔ y ∉ E := by
    have hmem := horacle y
    cases h : oracle y <;> simp [h] at hmem <;> simp [hmem]
  have hx' : x ∈ (seeds P).filter (fun a => oracle (id a) == false) :=
    List.mem_filter.mpr ⟨hx, (hfalse x).mpr hneg⟩
  unfold recover recoveryProgram
  rw [run_collect]
  cases hlist : (seeds P).filter (fun a => oracle (id a) == false) with
  | nil =>
    rw [hlist] at hx'
    simp at hx'
  | cons t rest =>
    have ht : t ∉ E := by
      have ht' : t ∈ (seeds P).filter (fun a => oracle (id a) == false) := by
        rw [hlist]
        exact List.mem_cons_self
      exact (hfalse t).mp (List.mem_filter.mp ht').2
    rw [run_collect]
    change Correct E (readEquation t ((moves t).filter fun entry => oracle entry.2 == true))
    rcases hE with rfl | hE
    · have hnil : ((moves t).filter fun entry => oracle entry.2 == true) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro a _ ha
        have hn := (horacle a.2).mp (by simpa using ha)
        exact Set.notMem_empty _ hn
      rw [hnil]
      rfl
    · obtain ⟨p, f, rhs, hf, he⟩ := affine_equation hE
      obtain ⟨g, hg, h⟩ := normalized_equation p f rhs hf he t ht
      exact readEquation_correct_of_normal_form oracle horacle t p g hg h

end MembershipQuery

/-- Recover an affine equation of total codimension one, or detect emptiness,
using at most one plus the sum of the sizes of the scalar coordinate fields. -/
theorem membership_reconstruction : MembershipQuerySpec.reconstruction := by
  intro P
  refine ⟨MembershipQuery.recover_query_bound P, ?_⟩
  intro E hE oracle horacle
  exact MembershipQuery.recover_correct E (hE.imp id And.right) oracle horacle

end TopicsUA.CSP.Affine
