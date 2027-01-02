import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.C02_03
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.Analytic
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.SequenceTrees

namespace PC2D1.FND06.C02_03
open PC2D1.FND05.SequenceTrees PC2D1.FND06.Analytic Set
open scoped Topology
universe u

private theorem cyl_mem (x : Baire) (n : ℕ) : PiNat.cylinder x n ∈ 𝓝 x :=
  (PiNat.isOpen_cylinder (fun _ => ℕ) x n).mem_nhds (PiNat.self_mem_cylinder x n)

private theorem cyl_eq {x y : Baire} {n : ℕ} :
    y ∈ PiNat.cylinder x n ↔ initial y n = initial x n := by
  rw [← cylinder_initial]
  change initial y (initial x n).length = _ ↔ _
  rw [length_initial]

private theorem refine_cyl {x : Baire} {U : Set Baire} (h : U ∈ 𝓝 x) :
    ∃ n, PiNat.cylinder x n ⊆ U := by
  obtain ⟨V, hVU, ho, hx⟩ := mem_nhds_iff.mp h
  obtain ⟨_, ⟨y, n, rfl⟩, hy, hv⟩ :=
    (PiNat.isTopologicalBasis_cylinders (fun _ => ℕ)).exists_subset_of_mem_open hx ho
  exact ⟨n, (PiNat.mem_cylinder_iff_eq.mp hy).symm ▸ hv.trans hVU⟩

theorem analytic_iff_closed_scheme {X : Type u} [TopologicalSpace X] [PolishSpace X]
    (A : Set X) : analytic A ↔ ∃ F : Word ℕ → Set X, (∀ s, IsClosed (F s)) ∧
      A = ⋃ a : Baire, ⋂ n : ℕ, F (initial a n) := by
  rw [analytic_iff_project]
  constructor
  · rintro ⟨P, hp, rfl⟩
    let D := fun s : Word ℕ => {x : X | ∃ a : Baire, (x,a) ∈ P ∧ a ∈ cylinder s}
    refine ⟨fun s => closure (D s), fun _ => isClosed_closure, ?_⟩
    ext x
    simp only [mem_iUnion, mem_iInter]
    constructor
    · rintro ⟨⟨z,a⟩, hz, rfl⟩
      exact ⟨a, fun n => subset_closure ⟨a, hz, by rw [cylinder_initial]; simp⟩⟩
    · rintro ⟨a, ha⟩
      refine ⟨(x,a), ?_, rfl⟩
      rw [← hp.closure_eq]
      apply mem_closure_iff_nhds.mpr
      intro W hw
      obtain ⟨U, hu, V, hv, hsub⟩ := mem_nhds_prod_iff.mp hw
      obtain ⟨n, hn⟩ := refine_cyl hv
      obtain ⟨z, hz, b, hb, hc⟩ := mem_closure_iff_nhds.mp (ha n) U hu
      rw [cylinder_initial] at hc
      exact ⟨(z,b), hsub ⟨hz, hn hc⟩, hb⟩
  · rintro ⟨F, hf, rfl⟩
    refine ⟨⋂ n : ℕ, {p : X × Baire | p.1 ∈ F (initial p.2 n)}, isClosed_iInter ?_, ?_⟩
    · intro n
      apply isOpen_compl_iff.mp
      apply isOpen_iff_mem_nhds.mpr
      rintro ⟨x,a⟩ hx
      apply mem_nhds_prod_iff.mpr
      refine ⟨(F (initial a n))ᶜ, (hf _).isOpen_compl.mem_nhds hx,
        _, cyl_mem a n, ?_⟩
      rintro ⟨z,b⟩ ⟨hz,hb⟩
      change z ∉ F (initial b n)
      rwa [cyl_eq.mp hb]
    · ext x
      simp only [mem_iUnion, mem_iInter, mem_image, mem_setOf_eq]
      exact ⟨fun ⟨a, ha⟩ => ⟨(x,a), ha, rfl⟩, fun ⟨p,h,e⟩ => e ▸ ⟨p.2,h⟩⟩

private theorem shorten {s t : Word ℕ} (h : List.IsPrefix s t) {a : Baire}
    (ha : initial a t.length = t) : initial a s.length = s := by
  apply List.ext_getElem (length_initial _ _)
  intro i _ hi
  have ht : i < (initial a t.length).length := by rw [ha]; exact hi.trans_le h.length_le
  have e := List.getElem_ofFn (f := fun j : Fin t.length => a j.val) (i := i) (h := ht)
  rw [h.getElem hi]
  simp only [initial, List.getElem_ofFn]
  have he : (initial a t.length)[i] = t[i]'(hi.trans_le h.length_le) := by simp [ha]
  exact e.symm.trans he

private def sectionTree (P : Set (Baire × Baire)) (x : Baire) :
    PC2D1.FND05.SequenceTrees.Tree ℕ :=
  ⟨{t | ∃ p ∈ P, initial p.1 t.length = initial x t.length ∧ initial p.2 t.length = t}, by
    intro s t h
    rintro ⟨p, hp, hx, ha⟩
    exact ⟨p, hp, cyl_eq.mp (PiNat.cylinder_anti x h.length_le (cyl_eq.mpr hx)),
      shorten h ha⟩⟩

theorem body_sectionTree {P : Set (Baire × Baire)} (hp : IsClosed P) (x a : Baire) :
    a ∈ body (sectionTree P x) ↔ (x,a) ∈ P := by
  constructor
  · intro h
    rw [← hp.closure_eq]
    apply mem_closure_iff_nhds.mpr
    intro W hw
    obtain ⟨U, hu, V, hv, hsub⟩ := mem_nhds_prod_iff.mp hw
    obtain ⟨m, hm⟩ := refine_cyl hu
    obtain ⟨n, hn⟩ := refine_cyl hv
    obtain ⟨p, hp', hx, ha⟩ := h (max m n)
    rw [length_initial] at hx ha
    exact ⟨p, hsub ⟨hm (PiNat.cylinder_anti x (le_max_left m n) (cyl_eq.mpr hx)),
      hn (PiNat.cylinder_anti a (le_max_right m n) (cyl_eq.mpr ha))⟩, hp'⟩
  · intro h n
    exact ⟨(x,a), h, rfl, by rw [length_initial]⟩

theorem analytic_iff_tree (A : Set Baire) : analytic A ↔
    ∃ T : Baire → PC2D1.FND05.SequenceTrees.Tree ℕ,
    (∀ (t : Word ℕ) (x y : Baire), initial x t.length = initial y t.length →
      (t ∈ (T x).val ↔ t ∈ (T y).val)) ∧
    ∀ x, x ∈ A ↔ (body (T x)).Nonempty := by
  constructor
  · intro h
    obtain ⟨P, hp, rfl⟩ := (analytic_iff_project A).mp h
    refine ⟨sectionTree P, ?_, ?_⟩
    · intro t x y e
      simp only [sectionTree, mem_setOf_eq, e]
    · intro x
      constructor
      · rintro ⟨⟨z,a⟩, hz, rfl⟩
        exact ⟨a, (body_sectionTree hp z a).mpr hz⟩
      · rintro ⟨a, ha⟩
        exact ⟨(x,a), (body_sectionTree hp x a).mp ha, rfl⟩
  · rintro ⟨T, hT, hA⟩
    apply (analytic_iff_closed_scheme A).mpr
    refine ⟨fun t => {x | t ∈ (T x).val}, ?_, ?_⟩
    · intro t
      apply isOpen_compl_iff.mp
      apply isOpen_iff_mem_nhds.mpr
      intro x hx
      exact Filter.mem_of_superset (cyl_mem x t.length) fun y hy h =>
        hx ((hT t y x (cyl_eq.mp hy)).mp h)
    · ext x
      simp only [mem_iUnion, mem_iInter, mem_setOf_eq]
      exact hA x

end PC2D1.FND06.C02_03
