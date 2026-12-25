import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C02_04
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C02_06_Identities
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_D03_04_Linear

namespace JointGeometry.Groebner

open MvPolynomial

universe u v

variable {n : ℕ} {K : Type u} [Field K]

local notation "P" => MvPolynomial (Fin n) K
local notation "E" => Fin n →₀ ℕ

private theorem linearExponent (d : E) (h : d.sum (fun _ e => e) ≤ 1) :
    d = 0 ∨ ∃ i, d = Finsupp.single i 1 := by
  classical
  by_cases hz : d = 0
  · exact Or.inl hz
  · right
    apply (Finsupp.sum_eq_one_iff d).mp
    have hpos : 0 < d.sum (fun _ e => e) := by
      obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hz
      exact (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)).trans_le
        (Finset.single_le_sum (fun j _ => Nat.zero_le (d j)) hi)
    omega

private theorem linearExponents_inf {d e : E}
    (hd : d = 0 ∨ ∃ i, d = Finsupp.single i 1)
    (he : e = 0 ∨ ∃ i, e = Finsupp.single i 1) (hne : d ≠ e) :
    d ⊓ e = 0 := by
  classical
  rcases hd with rfl | ⟨i, rfl⟩
  · simp
  rcases he with rfl | ⟨j, rfl⟩
  · simp
  have hij : i ≠ j := fun h => hne (h ▸ rfl)
  ext a
  by_cases hai : a = i
  · subst a
    simp [Finsupp.inf_apply, Ne.symm hij]
  · simp [Finsupp.inf_apply, Finsupp.single_apply, Ne.symm hai]

private theorem totalDegree_C_mul_le (a : K) (f : P) :
    (C a * f).totalDegree ≤ f.totalDegree := by
  simpa using (totalDegree_mul (C a) f)

private theorem cancel_linearLeader (m : MonomialOrder.{0, v} (Fin n)) {f g : P}
    (hf : f ≠ 0) (hg : m.leadingCoeff g = 1) (hd : m.degree g = m.degree f) :
    f - C (m.leadingCoeff f) * g = 0 ∨
      m.toSyn (m.degree (f - C (m.leadingCoeff f) * g)) < m.toSyn (m.degree f) := by
  let b := C (m.leadingCoeff f) * g
  have hfd := m.leadingCoeff_ne_zero_iff.mpr hf
  have hgd := m.leadingCoeff_ne_zero_iff.mp (hg.symm ▸ one_ne_zero)
  have hb : m.degree b = m.degree f := by
    rw [show b = C (m.leadingCoeff f) * g from rfl,
      m.degree_mul (C_eq_zero.not.mpr hfd) hgd,
      m.degree_C, zero_add, hd]
  have hbc : m.leadingCoeff b = m.leadingCoeff f := by simp [b, hg]
  have hc : (f - b).coeff (m.degree f) = 0 := by
    rw [coeff_sub, ← hb, ← MonomialOrder.leadingCoeff, hb,
      ← MonomialOrder.leadingCoeff, hbc, sub_self]
  change f - b = 0 ∨ _
  by_cases hr : f - b = 0
  · exact Or.inl hr
  right
  apply lt_of_le_of_ne
  · simpa [hb] using (m.degree_sub_le (f := f) (g := b))
  · intro he
    exact (m.coeff_degree_ne_zero_iff.mpr hr) (m.toSyn.injective he ▸ hc)

/-- Monic representatives of the linear pivots yield a Gröbner basis. -/
theorem linearGroebnerBasisExists (m : MonomialOrder.{0, v} (Fin n)) (F : List P)
    (hF : ∀ f ∈ F, f.totalDegree ≤ 1) :
    ∃ G : List P, isGroebnerBasis m (Ideal.span {f | f ∈ F}) G ∧
      ∀ g ∈ G, g.totalDegree ≤ 1 := by
  classical
  let I : Ideal P := Ideal.span {f | f ∈ F}
  let columns : Finset E := insert 0 (Finset.univ.image (fun i : Fin n => Finsupp.single i 1))
  -- Select one monic row for each attainable leader among these columns.
  let pivot (d : E) := ∃ g : P, g ∈ I ∧ g.totalDegree ≤ 1 ∧
    m.leadingCoeff g = 1 ∧ m.degree g = d
  let D := columns.filter pivot
  let row (d : E) : P := if h : pivot d then Classical.choose h else 0
  have hrow {d : E} (hd : d ∈ D) :
      row d ∈ I ∧ (row d).totalDegree ≤ 1 ∧
        m.leadingCoeff (row d) = 1 ∧ m.degree (row d) = d := by
    have hp := (Finset.mem_filter.mp hd).2
    simpa only [row, dite_eq_left hp] using Classical.choose_spec hp
  let G := D.toList.map row
  let J : Ideal P := Ideal.span {g | g ∈ G}
  have hmem {g : P} (hg : g ∈ G) :
      g ∈ I ∧ g.totalDegree ≤ 1 ∧ m.leadingCoeff g = 1 := by
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hg
    obtain ⟨hI, hdeg, hmonic, _⟩ := hrow (Finset.mem_toList.mp hd)
    exact ⟨hI, hdeg, hmonic⟩
  have hpivot {f : P} (hf : f ∈ I) (hdeg : f.totalDegree ≤ 1) (hne : f ≠ 0) :
      m.degree f ∈ D := by
    have hs := linearExponent _ ((le_totalDegree (m.degree_mem_support hne)).trans hdeg)
    refine Finset.mem_filter.mpr ⟨?_, ?_⟩
    · rcases hs with hs | ⟨i, hs⟩
      · simp [columns, hs]
      · simp [columns, hs]
    · have hlc := m.leadingCoeff_ne_zero_iff.mpr hne
      let a := (m.leadingCoeff f)⁻¹
      have ha : a ≠ 0 := inv_ne_zero hlc
      refine ⟨C a * f, I.mul_mem_left _ hf, (totalDegree_C_mul_le a f).trans hdeg, ?_, ?_⟩
      · simp [a, hlc]
      · rw [m.degree_mul (C_eq_zero.not.mpr ha) hne,
          m.degree_C, zero_add]
  -- Cancellation expresses every affine-linear member of I in the selected rows' ideal.
  have hlinear : ∀ f : P, f ∈ I → f.totalDegree ≤ 1 → f ∈ J := by
    have h : ∀ d : m.syn, ∀ f : P, m.toSyn (m.degree f) = d →
        f ∈ I → f.totalDegree ≤ 1 → f ∈ J := by
      intro d
      refine wellFounded_lt.induction
        (C := fun d => ∀ f : P, m.toSyn (m.degree f) = d →
          f ∈ I → f.totalDegree ≤ 1 → f ∈ J) d ?_
      intro d ih f hdf hf hdegree
      by_cases hfz : f = 0
      · simp [hfz]
      have hd := hpivot hf hdegree hfz
      let g := row (m.degree f)
      obtain ⟨hgI, hgdegree, hgmonic, hghead⟩ := hrow hd
      have hgJ : g ∈ J :=
        Ideal.subset_span (List.mem_map.mpr ⟨_, Finset.mem_toList.mpr hd, rfl⟩)
      let b := C (m.leadingCoeff f) * g
      have hbJ : b ∈ J := J.mul_mem_left _ hgJ
      have hrJ : f - b ∈ J := by
        rcases cancel_linearLeader m hfz hgmonic hghead with hz | hlt
        · change f - b = 0 at hz
          rw [hz]
          exact J.zero_mem
        · apply ih _ (hlt.trans_le hdf.le) (f - b) rfl
          · exact I.sub_mem hf (I.mul_mem_left _ hgI)
          · exact (totalDegree_sub _ _).trans
              (max_le hdegree ((totalDegree_C_mul_le _ g).trans hgdegree))
      simpa using J.add_mem hrJ hbJ
    exact fun f hf hdegree => h _ f rfl hf hdegree
  have hJI : J = I := le_antisymm
    (Ideal.span_le.mpr (fun _ hg => (hmem hg).1))
    (Ideal.span_le.mpr (fun f hf => hlinear f (Ideal.subset_span hf) (hF f hf)))
  have hmonic (i : Fin G.length) : m.leadingCoeff (G.get i) = 1 := (hmem (List.get_mem G i)).2.2
  have hheads : G.map m.degree = D.toList := by
    change (D.toList.map row).map m.degree = _
    rw [List.map_map]
    calc
      D.toList.map (m.degree ∘ row) = D.toList.map id :=
        List.map_congr_left (fun d hd => (hrow (Finset.mem_toList.mp hd)).2.2.2)
      _ = D.toList := List.map_id _
  have hdistinct {i j : Fin G.length} (hij : i ≠ j) :
      m.degree (G.get i) ≠ m.degree (G.get j) := by
    have hn : (G.map m.degree).Nodup := hheads.symm ▸ D.nodup_toList
    intro he
    let i' : Fin (G.map m.degree).length := ⟨i, by simp⟩
    let j' : Fin (G.map m.degree).length := ⟨j, by simp⟩
    have hh : (G.map m.degree).get i' = (G.map m.degree).get j' := by
      simpa [List.get_eq_getElem, i', j'] using he
    exact hij (Fin.ext (congrArg (fun k : Fin (G.map m.degree).length => k.val) (hn.injective_get hh)))
  -- A constant pivot has leader 1, coprime to every other leader.
  have hGB : isGroebnerBasis m J G := by
    apply (buchberger_iff_boundedPairs m G hmonic).mpr
    intro i j
    by_cases h : i = j
    · subst j
      refine ⟨fun _ => 0, ?_, ?_⟩
      · change m.sPolynomial (G.get i) (G.get i) = _
        simp
      · simp
    · have hshape (k : Fin G.length) :=
        linearExponent _ ((le_totalDegree (m.degree_mem_support
          (m.leadingCoeff_ne_zero_iff.mp (hmonic k ▸ one_ne_zero)))).trans
          (hmem (List.get_mem G k)).2.1)
      exact ⟨_, productCriterion m G i j (hmonic i) (hmonic j)
        (linearExponents_inf (hshape i) (hshape j) (hdistinct h))⟩
  refine ⟨G, ?_, fun _ hg => (hmem hg).2.1⟩
  change isGroebnerBasis m I G
  rwa [← hJI]

end JointGeometry.Groebner
