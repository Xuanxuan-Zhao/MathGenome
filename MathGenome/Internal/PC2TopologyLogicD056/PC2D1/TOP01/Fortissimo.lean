import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.TOP01.Fortissimo

open Set
open scoped Topology
universe u
namespace PC2D1.TOP01.Fortissimo

variable (D : Type u)
local instance : TopologicalSpace (Option D) := D10Topology.Ch18.Fortissimo.topology D

theorem isolated (d : D) : IsOpen ({some d} : Set (Option D)) :=
  (D10Topology.Ch18.Fortissimo.isolated_clopen D d).2

theorem nhds_none (U : Set (Option D)) : U ∈ 𝓝 (none : Option D) ↔
    ∃ A : Set D, A.Countable ∧ insert none (some '' Aᶜ) ⊆ U := by
  classical
  constructor
  · intro h
    have hc := D10Topology.Ch18.Fortissimo.countable_compl_of_nhds D h
    refine ⟨some ⁻¹' Uᶜ, hc.preimage (Option.some_injective D),
      insert_subset (mem_of_mem_nhds h) ?_⟩
    rintro _ ⟨d, hd, rfl⟩
    exact not_not.mp hd
  · rintro ⟨A, hc, h⟩
    have hp := h (mem_insert none _)
    apply IsOpen.mem_nhds _ hp
    apply D10Topology.Ch18.Fortissimo.open_of_countable_compl
    apply (hc.image some).mono
    rintro (_ | d) hx
    · exact (hx hp).elim
    · exact ⟨d, by_contra fun hd => hx (h (mem_insert_of_mem _ ⟨d, hd, rfl⟩)), rfl⟩

theorem hausdorff : T2Space (Option D) :=
  D10Topology.Ch18.Fortissimo.hausdorff D

/-- The countably many omitted points form a closed discrete subspace of K. -/
theorem compact_finite (K : Set (Option D)) (hK : IsCompact K) : K.Finite := by
  by_contra h
  obtain ⟨A, hA, hc, hi⟩ :=
    ((show K.Infinite from h).sdiff (finite_singleton none)).exists_subset_countable_infinite
  obtain ⟨hclosed, hdisc⟩ :=
    D10Topology.Ch18.Fortissimo.closed_discrete_of_countable D hc
      (fun hn => (hA hn).2 rfl)
  exact hi ((hK.of_isClosed_subset hclosed (hA.trans sdiff_subset)).finite hdisc)

theorem closed_on_compacts (K : Set (Option D)) (hK : IsCompact K) :
    IsClosed ((Subtype.val : K → Option D) ⁻¹' range some) := by
  let := hausdorff D
  let := (compact_finite D K hK).to_subtype
  exact (Set.toFinite _).isClosed

theorem omitted_limit [Uncountable D] :
    (none : Option D) ∈ closure (range some) \ range some := by
  refine ⟨mem_closure_iff.mpr ?_, by simp⟩
  intro U ho hp
  obtain ⟨A, hc, h⟩ := (nhds_none D U).mp (ho.mem_nhds hp)
  obtain ⟨d, hd⟩ : ∃ d : D, d ∉ A := by
    by_contra! hall
    exact not_countable_univ (α := D) (hc.mono (fun d _ => hall d))
  exact ⟨some d, h (mem_insert_of_mem _ ⟨d, hd, rfl⟩), ⟨d, rfl⟩⟩

theorem not_kSpace [Uncountable D] : ¬ IsKSpace (Option D) := by
  intro hk
  let := hk.2
  have h := (CompactlyCoherentSpace.isClosed_iff (range (some : D → Option D))).mpr
    (closed_on_compacts D)
  exact (omitted_limit D).2 (h.closure_eq ▸ (omitted_limit D).1)

end PC2D1.TOP01.Fortissimo
