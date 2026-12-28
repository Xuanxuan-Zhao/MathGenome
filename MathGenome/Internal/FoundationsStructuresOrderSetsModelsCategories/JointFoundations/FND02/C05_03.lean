import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.C05_03
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C05_02
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.HierarchyZF
import Batteries.Tactic.OpenPrivate

universe w
namespace JointFoundations.FND02
open Core Core.Truth Core.Constructible Core.Absolute Codes Codes.Grid
open private levelReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Hierarchy

/-- In the unrelativized hierarchy the extra assignment slot is unused. -/
theorem inL_iff_level {M : Type w} [Nonempty M] {E : M → M → Prop}
    {o : M} {D : Machine E o} {P : Programs} (C : Context D P)
    {α : Type} (s : α → M) (x : α) (a : M) :
    Core.satisfies E (Core.Constructible.inL P x) s ↔
      ∃ i m, level E P false false a i m ∧ E (s x) m := by
  simp only [Core.Constructible.inL, sat_ex, sat_inf, memClause, Option.elim]
  refine exists_congr fun i => exists_congr fun m => and_congr_left' ?_
  let t : Option (Option α) → M := fun j => j.elim m (fun k => k.elim i s)
  exact (levelReal C t false false (some none) (some none) none).trans
    (levelReal C ![a,i,m] false false 1 1 2).symm

theorem leastInnerModel : Specs.JointFoundations.FND02.leastInnerModel_type.{w} := by
  obtain ⟨P,T,hT,levels⟩ := constructibleLevels.{w}
  refine ⟨P,?_⟩
  intro M _ E H
  obtain ⟨machine,laws,abs⟩ := levels E H
  refine ⟨machine,?_⟩
  obtain ⟨o,ho,D,hD,r,_⟩ := machine
  have C : Context D P := ⟨H,ho,hD,r⟩
  let K := {x : M | Core.satisfies E (Core.Constructible.inL P ()) (fun _ => x)}
  have unionK : ∀ a, K = {x | ∃ i m, level E P false false a i m ∧ E x m} :=
    fun a => Set.ext fun x => inL_iff_level C (fun _ => x) () a
  have modelK : innerModel E ZF K := by
    rw [unionK o]
    exact ((hierarchyZF E H o ho D P hD r).2 o).1.1
  have ord := (Reflection.ordIff E o).mpr (Verify.omegaOrd H ho)
  have compare (W : Set M) (h : innerModel E ZF W) :
      K ⊆ W ∧ ∀ x : W, inside E W (Core.Constructible.inL P ()) (fun _ => x) ↔ x.val ∈ K := by
    let a : W := ⟨o,h.2.1 o ord⟩
    let : Nonempty W := ⟨a⟩
    have hw : modelsZF (sub E W) := h.2.2
    obtain ⟨_,_,_,_,_,st⟩ := abs W h.1 (fun σ hs => hw σ (hT hs))
    obtain ⟨p,hp,I,hI,rep,_⟩ := (levels (sub E W) hw).1
    have B : Context I P := ⟨hw,hp,hI,rep⟩
    have step := st.2.2.2 false false a
    have L := (laws o).2.1
    -- Each ambient index is in W. Uniqueness identifies the internal
    -- stage at that index with the entire ambient stage.
    have lift (x : M) (hx : x ∈ K) :
        ∃ i m : W, level (sub E W) P false false a i m ∧ E x m.val := by
      rw [unionK o] at hx
      obtain ⟨i,m,g,e⟩ := hx
      have oi := (L.2.1 i m g).1
      let j : W := ⟨i,h.2.1 i ((Reflection.ordIff E i).mpr oi)⟩
      obtain ⟨n,hn,_⟩ := (step j).2.1 oi
      have eq : m = n.val := (L.1 i oi).unique g (((step j).2.2 n).mp hn)
      exact ⟨j,n,hn,eq ▸ e⟩
    constructor
    · intro x hx
      obtain ⟨_,m,_,e⟩ := lift x hx
      exact h.1 x m.val e m.property
    intro x
    refine (inL_iff_level B (fun _ => x) () a).trans ?_
    constructor
    · rintro ⟨i,m,g,e⟩
      rw [unionK o]
      exact ⟨i.val,m.val,((step i).2.2 m).mp g,e⟩
    exact lift x.val
  refine ⟨unionK,modelK,?_,compare⟩
  let : Nonempty K := ⟨⟨o,modelK.2.1 o ord⟩⟩
  change Core.satisfies (sub E K) (Core.Constructible.vEqualsL P) default
  rw [Core.Constructible.vEqualsL,sat_all]
  intro x
  have hk : modelsZF (sub E K) := modelK.2.2
  obtain ⟨p,hp,I,hI,rep,_⟩ := (levels (sub E K) hk).1
  have B : Context I P := ⟨hk,hp,hI,rep⟩
  apply (inL_iff_level B _ _ p).mpr
  exact (inL_iff_level B (fun _ => x) () p).mp (((compare K modelK).2 x).mpr x.property)

end JointFoundations.FND02
