import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Affine.ExtraCoordinateGraph
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Affine.PreservedTables
import Batteries.Tactic.OpenPrivate
import Mathlib.Algebra.Module.ZMod
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! The affine graph argument for adding a single prime-field coordinate. -/

namespace TopicsUA.CSP.Affine

open scoped BigOperators
open private subgroup_of_sum_closed from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Affine.PreservedTables

/-- A surjective relation whose translated subgroup has trivial vertical kernel
is the graph of a translate of an additive homomorphism. -/
private theorem affine_graph_of_sum_closed {G : Type*} [AddCommGroup G] [Finite G]
    {m p : ℕ} [Fact (Nat.Prime p)] (hm : 2 ≤ m) (hp : p ∣ m - 1)
    {R : Set (G × ZMod p)}
    (hsum : ∀ a : Fin m → G × ZMod p, (∀ i, a i ∈ R) → (∑ i, a i) ∈ R)
    (honto : ∀ x : G, ∃ c : ZMod p, (x, c) ∈ R)
    (hmissing : ∃ x : G, (x, 0) ∉ R) :
    ∃ (f : G →+ ZMod p) (b : ZMod p), ∀ x c, (x, c) ∈ R ↔ f x + b = c := by
  classical
  let : NeZero p := ⟨(Fact.out : Nat.Prime p).ne_zero⟩
  obtain ⟨b, hb⟩ := honto 0
  let v : G × ZMod p := (0, b)
  let U : Set (G × ZMod p) := {z | z + v ∈ R}
  have hzero : 0 ∈ U := by simpa [U, v] using hb
  have hv : (∑ _i : Fin m, v) = v := by
    have hcast : ((m - 1 : ℕ) : ZMod p) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr hp
    have hmcast : (m : ZMod p) = 1 := by
      calc
        (m : ZMod p) = ((m - 1 + 1 : ℕ) : ZMod p) :=
          congrArg (fun k : ℕ => (k : ZMod p)) (by omega)
        _ = 1 := by simp [hcast]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    apply Prod.ext
    · change m • (0 : G) = 0
      simp
    · change m • b = b
      simp [nsmul_eq_mul, hmcast]
  let H := AddSubgroup.closure U
  have hH : (H : Set (G × ZMod p)) = U :=
    subgroup_of_sum_closed hm U hzero <| fun a ha => by
      change (∑ i, a i) + v ∈ R
      simpa only [Finset.sum_add_distrib, hv] using hsum (fun i => a i + v) ha
  have hmem (x : G) (c : ZMod p) : (x, c) ∈ H ↔ (x, c + b) ∈ R := by
    change (x, c) ∈ (H : Set (G × ZMod p)) ↔ _
    rw [hH]
    simp [U, v, Prod.mk_add_mk]
  have hfiber (x : G) : ∃ c : ZMod p, (x, c) ∈ H := by
    obtain ⟨c, hc⟩ := honto x
    exact ⟨c - b, (hmem x _).mpr (by simpa using hc)⟩
  have hker {c : ZMod p} (hc : ((0 : G), c) ∈ H) : c = 0 := by
    by_contra hcne
    have hall (y : ZMod p) : ((0 : G), y) ∈ H := by
      let a := y * c⁻¹
      have h : a.val • ((0 : G), c) = (0, y) := by
        apply Prod.ext
        · change a.val • (0 : G) = 0
          simp
        · change a.val • c = y
          rw [nsmul_eq_mul, ZMod.natCast_zmod_val]
          simp [a, mul_assoc, inv_mul_cancel₀ hcne]
      simpa only [h] using H.nsmul_mem hc a.val
    obtain ⟨x, hx⟩ := hmissing
    obtain ⟨c', hc'⟩ := hfiber x
    have hz : (x, -b) ∈ H := by
      have hcancel : c' + (-c' - b) = -b := by
        rw [← add_sub_assoc, add_neg_cancel, zero_sub]
      simpa only [Prod.mk_add_mk, add_zero, hcancel] using H.add_mem hc' (hall (-c' - b))
    exact hx (by simpa using (hmem x (-b)).mp hz)
  have huniq {x : G} {c d : ZMod p} (hc : (x, c) ∈ H) (hd : (x, d) ∈ H) : c = d := by
    apply sub_eq_zero.mp
    apply hker
    simpa [Prod.mk_sub_mk] using H.sub_mem hc hd
  choose f hf using hfiber
  let F : G →+ ZMod p :=
    { toFun := f
      map_zero' := huniq (hf 0) H.zero_mem
      map_add' := fun x y => huniq (hf (x + y)) (H.add_mem (hf x) (hf y)) }
  refine ⟨F, b, fun x c => ?_⟩
  constructor
  · intro hc
    have hc' : (x, c - b) ∈ H := (hmem x _).mpr (by simpa using hc)
    change f x + b = c
    rw [huniq (hf x) hc', sub_add_cancel]
  · rintro rfl
    exact (hmem x (f x)).mp (hf x)

/-- The exponent of a block forces its image in a different prime field to vanish. -/
private theorem map_single_eq_zero {p : ℕ} [Fact (Nat.Prime p)] (P : PrimeSpace)
    (f : P.Point →+ ZMod p) (q : P.primes) (hq : q.val ≠ p) (w : P.Block q) :
    f (Pi.single q w) = 0 := by
  have hkill : q.val • (Pi.single q w : P.Point) = 0 := by
    funext r i
    change q.val • Pi.single q w r i = 0
    by_cases hr : r = q
    · subst r
      simp [nsmul_eq_mul]
    · simp [Pi.single_eq_of_ne hr]
  have hmul : (q.val : ZMod p) * f (Pi.single q w) = 0 := by
    have h : f (q.val • Pi.single q w) = f 0 := congrArg f hkill
    rw [map_nsmul, map_zero, nsmul_eq_mul] at h
    exact h
  have hcast : (q.val : ZMod p) ≠ 0 := by
    intro h
    exact hq (((P.isPrime q.val q.property).dvd_iff_eq
      (Fact.out : Nat.Prime p).ne_one).mp ((ZMod.natCast_eq_zero_iff _ _).mp h))
  exact (mul_eq_zero.mp hmul).resolve_left hcast

/-- A nonzero functional on one block cuts out a translate of its kernel in
that block and leaves every other block unrestricted. -/
private theorem equation_codimension_one (P : PrimeSpace) (q : P.primes)
    (f : P.Block q →ₗ[P.Scalar q] P.Scalar q) (hf : f ≠ 0) (b : P.Scalar q) :
    IsAffineOfCodimension {x : P.Point | f (x q) = b} 1 := by
  classical
  obtain ⟨w, hw⟩ := LinearMap.surjective hf b
  let D (r : P.primes) : Submodule (P.Scalar r) (P.Block r) :=
    if h : r = q then h.symm ▸ f.ker else ⊤
  let E : AffineSubset P := ⟨Pi.single q w, D⟩
  refine ⟨E, ?_, ?_⟩
  · ext x
    change (∀ r, x r - Pi.single q w r ∈ D r) ↔ f (x q) = b
    constructor
    · intro hx
      simpa [D, LinearMap.mem_ker, map_sub, hw, sub_eq_zero] using hx q
    · intro hx r
      by_cases hr : r = q
      · subst r
        simp [D, LinearMap.mem_ker, map_sub, hw, hx]
      · simp [D, hr]
  · have hdim (r : P.primes) : Module.finrank (P.Scalar r) (P.Block r) = P.dimension r := by
      simp [PrimeSpace.Block]
    change (∑ r : P.primes, (P.dimension r - Module.finrank (P.Scalar r) (D r))) = 1
    rw [Finset.sum_eq_single q]
    · have h := Module.Dual.finrank_ker_add_one_of_ne_zero hf
      rw [hdim] at h
      have hD : D q = f.ker := by simp [D]
      rw [hD]
      omega
    · intro r _ hr
      have hD : D r = ⊤ := by simp [D, hr]
      rw [hD, finrank_top, hdim, Nat.sub_self]
    · simp

/-- A preserved relation on the parameter space with one extra prime coordinate
has empty zero slice or a single affine equation of codimension one. -/
theorem zero_slice_empty_or_codimension_one {m p : ℕ} [Fact (Nat.Prime p)]
    (P : PrimeLinearSpace m) (R : Set (P.Point × ZMod p))
    (hp : p ∣ m - 1) (_hne : R.Nonempty)
    (hR : ∀ a : Fin m → P.Point × ZMod p, (∀ i, a i ∈ R) →
      (P.toPrimeSpace.sumInputs (fun i => (a i).1), ∑ i, (a i).2) ∈ R)
    (honto : ∀ x : P.Point, ∃ c : ZMod p, (x, c) ∈ R)
    (hmissing : ∃ x : P.Point, (x, 0) ∉ R) :
    let S : Set P.Point := {x | (x, 0) ∈ R}
    S = ∅ ∨
      (IsAffineOfCodimension S 1 ∧
        ∃ (q : P.primes) (_hq : q.val = p)
          (f : P.Block q →ₗ[P.Scalar q] P.Scalar q) (hf : f ≠ 0) (b : P.Scalar q),
          (Equation.linear q f hf b).points = S) := by
  classical
  dsimp only
  have hsum (a : Fin m → P.Point × ZMod p) (ha : ∀ i, a i ∈ R) :
      (∑ i, a i) ∈ R := by
    have hfst := map_sum (AddMonoidHom.fst P.Point (ZMod p)) a Finset.univ
    have hsnd := map_sum (AddMonoidHom.snd P.Point (ZMod p)) a Finset.univ
    have h : (∑ i, a i) =
        (P.toPrimeSpace.sumInputs (fun i => (a i).1), ∑ i, (a i).2) := by
      apply Prod.ext
      · change (∑ i, a i).1 = ∑ i, (a i).1 at hfst
        rw [hfst]
        funext r j
        simp [PrimeSpace.sumInputs, Finset.sum_apply]
      · exact hsnd
    rw [h]
    exact hR a ha
  obtain ⟨f, b, hgraph⟩ := affine_graph_of_sum_closed
    (le_trans (by decide : 2 ≤ 3) P.validArity.1) hp hsum honto hmissing
  by_cases hempty : ∀ x : P.Point, (x, (0 : ZMod p)) ∉ R
  · left
    exact Set.eq_empty_iff_forall_notMem.mpr hempty
  right
  push Not at hempty
  obtain ⟨x₀, hx₀⟩ := hempty
  obtain ⟨x₁, hx₁⟩ := hmissing
  have hf : f ≠ 0 := by
    intro h
    apply hx₁
    apply (hgraph x₁ 0).mpr
    simpa [h] using (hgraph x₀ 0).mp hx₀
  have hsplit (x : P.Point) : (∑ r : P.primes, f (Pi.single r (x r))) = f x := by
    rw [← map_sum]
    congr 1
    funext r
    rw [Finset.sum_apply, Finset.sum_pi_single]
    simp
  obtain ⟨q, hq⟩ : ∃ q : P.primes, q.val = p := by
    by_contra! h
    apply hf
    apply AddMonoidHom.ext
    intro x
    rw [← hsplit x]
    exact Finset.sum_eq_zero fun r _ => map_single_eq_zero P.toPrimeSpace f r (h r) (x r)
  have hfactor (x : P.Point) : f (Pi.single q (x q)) = f x := by
    rw [← hsplit x, Finset.sum_eq_single q]
    · intro r _ hr
      exact map_single_eq_zero P.toPrimeSpace f r (fun h => hr (Subtype.ext (h.trans hq.symm))) (x r)
    · simp
  let e := ZMod.ringEquivCongr hq
  let g : P.Block q →ₗ[P.Scalar q] P.Scalar q :=
    (e.symm.toAddMonoidHom.comp
      (f.comp (AddMonoidHom.single (fun r : P.primes => P.Block r) q))).toZModLinearMap q.val
  have hg (x : P.Point) : g (x q) = e.symm (f x) := by
    change e.symm (f (Pi.single q (x q))) = _
    rw [hfactor]
  have hgne : g ≠ 0 := by
    intro h
    apply hf
    apply AddMonoidHom.ext
    intro x
    have hx := hg x
    rw [h, LinearMap.zero_apply, ← map_zero e.symm] at hx
    exact (e.symm.injective hx).symm
  have hEq :
      {x : P.Point | g (x q) = e.symm (-b)} = {x : P.Point | (x, 0) ∈ R} := by
    ext x
    change g (x q) = e.symm (-b) ↔ (x, 0) ∈ R
    rw [hg, e.symm.injective.eq_iff, hgraph]
    exact eq_neg_iff_add_eq_zero
  refine ⟨?_, q, hq, g, hgne, e.symm (-b), hEq⟩
  rw [← hEq]
  exact equation_codimension_one P.toPrimeSpace q g hgne _

end TopicsUA.CSP.Affine
