import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.D03_09
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.D03_01
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.C05_08
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.C01_03
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.C02_01

namespace PC2D1.FND06.C05_08
open FND05.SequenceTrees Analytic Spaces Filter
open PC2D1.FND06.C02_01
noncomputable section
universe u v

variable {X : Type u} [TopologicalSpace X] [PolishSpace X]
  {Y : Type v} [TopologicalSpace Y] [PolishSpace Y]

section
variable [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]

lemma memCode {X : Type u} {Y : Type v} {f : X → Y} (hi : Function.Injective f) {A : Set X} {x : X} :
    f x ∈ f '' A ↔ x ∈ A := by simp [Set.mem_image, hi.eq_iff]

lemma imageCoanalytic {f : X → Y} (hf : Measurable f) (hi : Function.Injective f)
    {A : Set X} (ha : coanalytic A) : coanalytic (f '' A) := by
  rw [coanalytic_iff]
  have eq : (f '' A)ᶜ = f '' Aᶜ ∪ (Set.range f)ᶜ := by
    ext y
    by_cases h : y ∈ Set.range f
    · obtain ⟨x,rfl⟩ := h
      simp [memCode hi]
    · have hn : ∀ B : Set X, y ∉ f '' B := fun _ ⟨x,_,e⟩ => h ⟨x,e⟩
      simp [h,hn]
  rw [eq,Set.union_eq_iUnion]
  apply analytic_iUnion
  rintro (_|_)
  · exact analytic_of_borel (hf.measurableEmbedding hi).measurableSet_range.compl
  · exact analytic_image hf ha

lemma coding (X : Type u) [TopologicalSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] :
    ∃ f : X → Baire, Measurable f ∧ Function.Injective f ∧
      ∀ (s : ℕ → X) x, Tendsto (f ∘ s) atTop (nhds (f x)) → Tendsto s atTop (nhds x) := by
  obtain ⟨D,hD,g,hg,hb⟩ := C01_03.closed_baire_bijection X
  let := hD.polishSpace
  let e := Equiv.ofBijective g hb
  have hm : Measurable e.symm := by
    apply (hg.measurableEmbedding hb.1).measurable_comp_iff.mp
    change Measurable (e ∘ e.symm)
    simpa using (measurable_id : Measurable (id : X → X))
  refine ⟨Subtype.val ∘ e.symm,measurable_subtype_coe.comp hm,
    Subtype.val_injective.comp e.symm.injective,fun s x h => ?_⟩
  have ht : Tendsto (e.symm ∘ s) atTop (nhds (e.symm x)) := tendsto_subtype_rng.mpr h
  have hc : Continuous e := hg
  simpa [Function.comp_def] using (hc.tendsto _).comp ht

lemma pullComparison {A : Set X} {f : X → Y} (hf : Measurable f)
    (hi : Function.Injective f) {φ : ℕ → Y → Ordinal.{1}} {R}
    (h : Comparison (f '' A) φ R) : Comparison A (fun n => φ n ∘ f) R := by
  let g : ℕ × X × X → ℕ × Y × Y := fun p => (p.1,f p.2.1,f p.2.2)
  have hg : Measurable g := measurable_fst.prodMk
    ((hf.comp measurable_snd.fst).prodMk (hf.comp measurable_snd.snd))
  obtain ⟨⟨L,hL,hl⟩,hc⟩ := h
  refine ⟨⟨g ⁻¹' L,analytic_preimage hg hL,fun n x y hy => ?_⟩,?_⟩
  · simpa [g,memCode hi] using
      hl n (f x) (f y) (Set.mem_image_of_mem f hy)
  · rw [coanalytic_iff] at hc ⊢
    convert analytic_preimage hg hc using 1
    ext p
    simp only [Set.mem_compl_iff, Set.mem_setOf_eq, Set.mem_preimage, g, memCode hi, Function.comp_apply]
end

lemma transferScale (h : ∀ A : Set Baire, coanalytic A → ∃ φ, IsScale A φ) :
    Expected.scale.{u} := by
  intro X _ _ A ha
  let := borel X
  let : BorelSpace X := ⟨rfl⟩
  obtain ⟨f,hf,hi,ht⟩ := coding X
  obtain ⟨φ,hs,hw,hc⟩ := h _ (imageCoanalytic hf hi ha)
  refine ⟨fun n => φ n ∘ f,pullComparison hf hi hs,pullComparison hf hi hw,?_⟩
  intro s l hm he
  obtain ⟨_,⟨x,hx,rfl⟩,hp,hb⟩ := hc (f ∘ s) l (fun i => Set.mem_image_of_mem f (hm i)) he
  exact ⟨x,hx,ht s x hp,hb⟩

lemma transferGraph (h : ∀ P : Set (Baire × Baire), coanalytic P →
    ∃ G, coanalytic G ∧ IsUniformization P G) : Expected.uniformization.{u,v} := by
  intro X _ _ Y _ _ P hp
  let := borel X
  let : BorelSpace X := ⟨rfl⟩
  let := borel Y
  let : BorelSpace Y := ⟨rfl⟩
  obtain ⟨f,hf,hi,_⟩ := coding X
  obtain ⟨g,hg,hj,_⟩ := coding Y
  let k : X × Y → Baire × Baire := fun p => (f p.1,g p.2)
  have hk : Measurable k := (hf.comp measurable_fst).prodMk (hg.comp measurable_snd)
  have inj : Function.Injective k := fun _ _ e =>
    Prod.ext (hi (congrArg Prod.fst e)) (hj (congrArg Prod.snd e))
  obtain ⟨G,hG,sub,sel⟩ := h _ (imageCoanalytic hk inj hp)
  refine ⟨k ⁻¹' G,analytic_preimage hk ((coanalytic_iff _).mp hG),
    fun p h => (memCode inj).mp (sub h),?_⟩
  rintro x ⟨y,hy⟩
  obtain ⟨b,hb,uniq⟩ := sel (f x) ⟨g y,Set.mem_image_of_mem k hy⟩
  obtain ⟨p,_,he⟩ := sub hb
  have eg : g p.2 = b := congrArg Prod.snd he
  refine ⟨p.2,?_,fun w hw => hj ((uniq (g w) hw).trans eg.symm)⟩
  change (f x,g p.2) ∈ G
  rwa [eg]

open FND05 Lightface C05_01 C05_02 EffScale

lemma relativize {A : Set Baire} (ha : coanalytic A) : ∃ z, Pi11 z (reals A) := by
  obtain ⟨T,hT⟩ := D03_01.treeCode ((coanalytic_iff _).mp ha)
  obtain ⟨Z,hZ⟩ := D03_01.columnsExist (fun _ : Unit => nodeSet T)
  obtain ⟨k,hk⟩ := hZ ()
  refine ⟨some Z,(trees _ _).mpr ⟨T,D03_01.colTree hk,?_⟩⟩
  exact funext fun a => funext fun x => propext (hT a x).symm

lemma closedBody (T : SequenceTrees.Tree (Numbers 3)) : IsClosed (body T) := by
  apply isOpen_compl_iff.mp
  apply isOpen_iff_forall_mem_open.mpr
  intro p hp
  change ¬ ∀ n, initial p n ∈ T.val at hp
  obtain ⟨n,hn⟩ := not_forall.mp hp
  refine ⟨PiNat.cylinder p n, ?_, PiNat.isOpen_cylinder _ _ _, PiNat.self_mem_cylinder _ _⟩
  intro q hq h
  have e : initial q n = initial p n := by
    rw [SequenceTrees.initial,SequenceTrees.initial,List.ofFn_inj]
    exact funext fun i => (PiNat.mem_cylinder_iff.mp hq) i i.isLt
  exact hn (e ▸ h n)

lemma sigmaPair {m z} {P : Lightface.Relation m 2} (h : Sigma11 z P) (a : Numbers m) :
    analytic {p : Baire × Baire | P a ![p.1,p.2]} := by
  obtain ⟨T,_,rfl⟩ := (trees z P).mp h
  let f : (Baire × Baire) × Baire → SequenceTrees.Stream (Numbers 3) :=
    fun p => rows (Fin.cons p.2 (![p.1.1,p.1.2] : Reals 2) : Reals 3)
  have hf : Continuous f := by
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    fin_cases j
    · exact (continuous_apply i).comp continuous_snd
    · exact (continuous_apply i).comp continuous_fst.fst
    · exact (continuous_apply i).comp continuous_fst.snd
  refine (analytic_iff_closed _).mpr ⟨_,(closedBody (T a)).preimage hf,?_⟩
  ext p
  exact ⟨fun ⟨w,hw⟩ => ⟨(p,w),hw,rfl⟩,fun ⟨⟨q,w⟩,hw,e⟩ => by
    change q = p at e
    subst q
    exact ⟨w,hw⟩⟩

lemma sigmaIndexed {z} {P : Lightface.Relation 1 2} (h : Sigma11 z P) :
    analytic {p : ℕ × Baire × Baire | P ![p.1] ![p.2.1,p.2.2]} := by
  let S (n : ℕ) := {p : Baire × Baire | P ![n] ![p.1,p.2]}
  have eq : {p : ℕ × Baire × Baire | P ![p.1] ![p.2.1,p.2.2]} =
      ⋃ n, Prod.mk n '' S n := by
    ext p
    rw [Set.mem_iUnion]
    exact ⟨fun hp => ⟨p.1,p.2,hp,rfl⟩,fun ⟨_,_,hp,e⟩ => e ▸ hp⟩
  rw [eq]
  exact analytic_iUnion fun n =>
    analytic_image (measurable_const.prodMk measurable_id) (sigmaPair h ![n])

lemma baireScale (A : Set Baire) (ha : coanalytic A) : ∃ φ, IsScale A φ := by
  obtain ⟨z,hz⟩ := relativize ha
  obtain ⟨_,r,_,⟨L,W,hL,hW,eq,hs,hw⟩,st,_⟩ := D03_09.scale z A hz
  refine ⟨value r,⟨⟨_,sigmaIndexed hL,fun n x y hy => (eq ![n] ![x,y] hy).1⟩,
    sigmaIndexed hs⟩,⟨⟨_,sigmaIndexed hW,fun n x y hy => (eq ![n] ![x,y] hy).2⟩,
    sigmaIndexed hw⟩,?_⟩
  intro s l h e
  obtain ⟨x,hx,ht,hb,_⟩ := st s l h e
  exact ⟨x,hx,ht,hb⟩

lemma baireGraph (P : Set (Baire × Baire)) (hp : coanalytic P) :
    ∃ G, coanalytic G ∧ IsUniformization P G := by
  let f : Baire → Baire × Baire := fun u => (columns 0 2 u 0,columns 0 2 u 1)
  have hf : Continuous f :=
    (continuous_pi fun i => continuous_apply (address 0 2 i 0)).prodMk
    (continuous_pi fun i => continuous_apply (address 0 2 i 1))
  let A := f ⁻¹' P
  have ha : coanalytic A := analytic_preimage hf.measurable ((coanalytic_iff _).mp hp)
  have eq (x y : Baire) : EffScale.zip x y ∈ A ↔ (x,y) ∈ P := by
    simp [A,f,D03_09.splitZip]
  obtain ⟨z,hz⟩ := relativize ha
  obtain ⟨_,r,_,c,s,t⟩ := D03_09.scale z A hz
  refine ⟨{p | D03_09.sectionGraph A r p.1 p.2},
    sigmaPair (D03_09.graphPi c) Fin.elim0,?_,?_⟩
  · intro p h
    exact (eq _ _).mp ((show D03_09.sectionGraph A r p.1 p.2 from h) 0).1
  · rintro x ⟨y,hy⟩
    exact D03_09.simultaneous s t x ⟨y,(eq x y).mpr hy⟩

theorem scale : Expected.scale.{u} := transferScale baireScale

theorem uniformization : Expected.uniformization.{u,v} := transferGraph baireGraph

theorem borelUniformization : Expected.borelUniformization.{u,v} := by
  intro X _ _ Y _ _ P hp
  let := borel (X × Y)
  let : BorelSpace (X × Y) := ⟨rfl⟩
  apply uniformization P
  rw [coanalytic_iff]
  exact analytic_of_borel hp.compl

end
end PC2D1.FND06.C05_08
