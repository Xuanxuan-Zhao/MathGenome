import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.C02_10
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.C02_06
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.C02_10a
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.CompactTree
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.C01_03
import Batteries.Tactic.OpenPrivate

namespace PC2D1.FND06.C02_10
open TopologicalSpace Analytic Set Effros TreeOrder
open private large from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.CompactTree
universe u v
variable {X : Type u} [TopologicalSpace X] [PolishSpace X]

private def cert (p : Closeds X × Closeds X) : Prop :=
  p.2 ∈ hit univ ∧
  ∀ i : countableBasis X, p.2 ∈ hit i.val →
    p.1 ∈ hit i.val ∧ ∃ j k : countableBasis X, Disjoint j.val k.val ∧
      p.2 ∈ hit (i.val ∩ j.val) ∧ p.2 ∈ hit (i.val ∩ k.val)

private theorem cert_meas : MeasurableSet {p : Closeds X × Closeds X | cert p} := by
  let := (countable_countableBasis X).to_subtype
  have hm (U : Set X) (h : IsOpen U) :=
    measurableSet_setOfPred.mp (show MeasurableSet {F : Closeds X | F ∈ hit U} from
      measurable_hit h)
  have op (i : countableBasis X) := isOpen_of_mem_countableBasis i.property
  rw [measurableSet_setOfPred]
  unfold cert
  exact ((hm univ isOpen_univ).comp measurable_snd).and
    (Measurable.forall fun i => ((hm _ (op i)).comp measurable_snd).imp
      (((hm _ (op i)).comp measurable_fst).and
        (Measurable.exists fun j => Measurable.exists fun k => measurable_const.and
          (((hm _ ((op i).inter (op j))).comp measurable_snd).and
           ((hm _ ((op i).inter (op k))).comp measurable_snd)))))

private theorem projection :
    {F : Closeds X | (F : Set X).Countable}ᶜ =
      Prod.fst '' {p : Closeds X × Closeds X | cert p} := by
  ext F
  constructor
  · intro h
    obtain ⟨P,hp,⟨a,ha⟩,hs⟩ :=
      exists_perfect_nonempty_of_isClosed_of_not_countable F.isClosed h
    refine ⟨(F,⟨P,hp.closed⟩), ⟨⟨a,ha,mem_univ _⟩, ?_⟩, rfl⟩
    rintro i ⟨x,hx,hi⟩
    obtain ⟨y,⟨hy,hyP⟩,hne⟩ := preperfect_iff_nhds.mp hp.acc x hx _
      ((isOpen_of_mem_countableBasis i.property).mem_nhds hi)
    obtain ⟨U,V,hu,hv,hxu,hyv,hd⟩ := t2_separation hne.symm
    obtain ⟨J,hj,hxj,hju⟩ := (isBasis_countableBasis X).exists_subset_of_mem_open hxu hu
    obtain ⟨K,hk,hyk,hkv⟩ := (isBasis_countableBasis X).exists_subset_of_mem_open hyv hv
    exact ⟨⟨x,hs hx,hi⟩, ⟨J,hj⟩, ⟨K,hk⟩, hd.mono hju hkv,
      ⟨x,hx,hi,hxj⟩, ⟨y,hyP,hy,hyk⟩⟩
  · rintro ⟨⟨G,P⟩,⟨⟨a,ha,-⟩,h⟩,rfl⟩
    have hs : (P : Set X) ⊆ G := by
      intro x hx
      by_contra hn
      obtain ⟨U,hu,hxu,huG⟩ := (isBasis_countableBasis X).exists_subset_of_mem_open
        (show x ∈ (G : Set X)ᶜ from hn) G.isClosed.isOpen_compl
      obtain ⟨y,hy,hyu⟩ := (h ⟨U,hu⟩ ⟨x,hx,hxu⟩).1
      exact huG hyu hy
    have hp : Perfect (P : Set X) := by
      refine ⟨P.isClosed, preperfect_iff_nhds.mpr ?_⟩
      intro x hx U hu
      obtain ⟨I,hi,hxi,his⟩ := (isBasis_countableBasis X).mem_nhds_iff.mp hu
      obtain ⟨j,k,hd,⟨y,hy,hyi,hyj⟩,z,hz,hzi,hzk⟩ := (h ⟨I,hi⟩ ⟨x,hx,hxi⟩).2
      by_cases e : y = x
      · exact ⟨z,⟨his hzi,hz⟩,fun ez => disjoint_left.mp hd hyj ((ez.trans e.symm) ▸ hzk)⟩
      · exact ⟨y,⟨his hyi,hy⟩,e⟩
    obtain ⟨f,hf,hr⟩ := CantorInOpen.exists_embedding_inter hp isOpen_univ
      ⟨a,mem_univ _,ha⟩
    exact large hf (hr.trans (inter_subset_right.trans hs))

private theorem upper [StandardBorelSpace (Closeds X)] :
    standardCoanalytic {F : Closeds X | (F : Set X).Countable} := by
  letI := upgradeStandardBorel (Closeds X)
  apply (C02_01.standardCoanalytic_iff _).mpr
  rw [C02_01.coanalytic_iff, projection]
  exact C02_01.analytic_projection (C02_01.analytic_of_borel cert_meas)

private theorem inclusion :
    @Measurable (Compacts X) (Closeds X) (borel _) _ Compacts.toCloseds := by
  rw [← (C02_10a.closed_sets X).2.2]
  exact Measurable.of_comap_le le_rfl

private theorem contTree :
    letI := CompactTree.treeTopology
    Continuous asTree := by
  classical
  apply continuous_induced_rng.mpr
  convert (continuous_subtype_val : Continuous (fun T : Tr => T.val)) using 1
  funext T s
  apply Bool.eq_iff_iff.mpr
  exact @decide_eq_true_iff (s ∈ (asTree T).val) (Classical.propDecidable _)

theorem compact_complete : Expected.compact_complete.{u,v} := by
  intro X _ _ _
  letI := upgradeIsCompletelyMetrizable X
  letI : PolishSpace (Compacts X) := by infer_instance
  refine ⟨inferInstance, ?_, ?_⟩
  · letI := (C02_10a.closed_sets X).1
    letI := upgradeStandardBorel (Closeds X)
    letI := borel (Compacts X)
    letI : BorelSpace (Compacts X) := ⟨rfl⟩
    have h := (C02_01.standardCoanalytic_iff _).mp (upper (X := X))
    exact C02_01.analytic_preimage inclusion ((C02_01.coanalytic_iff _).mp h)
  · intro Y _ _ _ A hA
    obtain ⟨f,hf,he⟩ := C02_06.reduce_wf A hA
    letI := CompactTree.treeTopology
    obtain ⟨_,K,_,hk,hr⟩ := CompactTree.reduction X
    refine ⟨K ∘ asTree ∘ f, hk.comp (contTree.comp hf), ?_⟩
    rw [he]
    ext y
    exact (not_nonempty_iff_eq_empty.trans (hr (asTree (f y))).2.1.symm)

theorem closed_complete : Expected.closed_complete.{u,v} := by
  intro X _ _ _
  letI := (C02_10a.closed_sets X).1
  refine ⟨inferInstance, upper, ?_⟩
  intro Y m s A hA
  obtain ⟨t,ht,hp⟩ := s.polish
  obtain ⟨r,_,pr,zr,he,_⟩ := @C01_03.refine_borel Y t hp ∅ countable_empty
    (by simp)
  letI : TopologicalSpace Y := r
  letI : BorelSpace Y := ⟨ht.measurable_eq.trans he.symm⟩
  have ha := (C02_01.standardCoanalytic_iff A).mp hA
  obtain ⟨_,_,red⟩ := compact_complete.{u,v} X
  obtain ⟨f,hf,heq⟩ := red A ha
  letI := borel (Compacts X)
  letI : BorelSpace (Compacts X) := ⟨rfl⟩
  exact ⟨Compacts.toCloseds ∘ f, inclusion.comp hf.measurable, heq⟩

end PC2D1.FND06.C02_10
