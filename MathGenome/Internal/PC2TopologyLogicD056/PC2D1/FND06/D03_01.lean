import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.D03_01
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.FastCodes
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.C02_01
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.C02_02
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.D02_02
import Batteries.Tactic.OpenPrivate

namespace PC2D1.FND06.D03_01
open FND05 SequenceTrees Presented Analytic C02_01
open Lightface C05_01 Oracle FND04.PairData FND04.Pair
open private init_take from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.Lightface
open private evenBit from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.TreeNormalForm
noncomputable section
universe u v
set_option maxHeartbeats 800000

theorem names : Expected.names.{u} :=
  ⟨FastCodes.arithmetic, FastCodes.topology, FastCodes.computation, FastCodes.classes,
    D02_02.ordinaryTheorem, D02_02.relativeTheorem⟩

abbrev Paths := SequenceTrees.Stream (Numbers 2)

lemma samePrefix (p q : Paths) (n : ℕ) :
    initial q n = initial p n ↔ q ∈ PiNat.cylinder p n := by
  rw [PiNat.mem_cylinder_iff, SequenceTrees.initial, SequenceTrees.initial, List.ofFn_inj]
  exact ⟨fun h i hi => congrFun h ⟨i,hi⟩, fun h => funext fun i => h i i.isLt⟩

lemma closedPaths (T : SequenceTrees.Tree (Numbers 2)) : IsClosed (body T) := by
  apply isOpen_compl_iff.mp
  apply isOpen_iff_forall_mem_open.mpr
  intro p hp
  change ¬ ∀ n, initial p n ∈ T.val at hp
  obtain ⟨n,hn⟩ := not_forall.mp hp
  refine ⟨PiNat.cylinder p n, ?_, PiNat.isOpen_cylinder _ _ _, PiNat.self_mem_cylinder _ _⟩
  intro q hq h
  exact hn ((samePrefix p q n).mpr hq ▸ h n)

lemma treeOfClosed {F : Set Paths} (hF : IsClosed F) :
    ∃ T : SequenceTrees.Tree (Numbers 2), body T = F := by
  let S : Set (Word (Numbers 2)) := {s | ∃ p ∈ F, initial p s.length = s}
  have ht : IsTree S := by
    rintro s t h ⟨p,hp,e⟩
    refine ⟨p,hp,?_⟩
    rw [← init_take p h.length_le,e]
    obtain ⟨u,rfl⟩ := h
    simp
  refine ⟨⟨S,ht⟩,Set.ext fun p => ⟨fun hp => ?_,fun hp n => ?_⟩⟩
  · by_contra hn
    obtain ⟨n,h⟩ := PiNat.exists_disjoint_cylinder hF hn
    obtain ⟨q,hq,e⟩ := hp n
    rw [show (initial p n).length = n from List.length_ofFn] at e
    exact Set.disjoint_left.mp h hq ((samePrefix p q n).mp e)
  · exact ⟨p,hp,by rw [show (initial p n).length = n from List.length_ofFn]⟩

def pack (p : Baire × Baire) : Paths :=
  rows (Fin.cons p.2 (fun _ : Fin 1 => p.1) : Reals 2)

def unpack (s : Paths) : Baire × Baire := (fun i => s i 1,fun i => s i 0)

lemma packCont : Continuous pack := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  fin_cases j
  · exact (continuous_apply i).comp continuous_snd
  · exact (continuous_apply i).comp continuous_fst

lemma unpackCont : Continuous unpack := by
  exact (continuous_pi fun i => (continuous_apply 1).comp (continuous_apply i)).prodMk
    (continuous_pi fun i => (continuous_apply 0).comp (continuous_apply i))

lemma projectRows (T : Trees 0 1) (a : Numbers 0) (x : Reals 1) :
    projects T a x ↔ ∃ w, pack (x 0,w) ∈ body (T a) := by
  have e : (fun _ : Fin 1 => x 0) = x := funext fun j => congrArg x (Subsingleton.elim _ _)
  dsimp only [pack,projects]
  rw [e]

lemma treeCode {B : Set Baire} (hB : analytic B) :
    ∃ T : Trees 0 1, ∀ a x, projects T a x ↔ x 0 ∈ B := by
  obtain ⟨F,hF,rfl⟩ := (analytic_iff_closed B).mp hB
  obtain ⟨T,hT⟩ := treeOfClosed (hF.preimage unpackCont)
  refine ⟨fun _ => T,fun a x => ?_⟩
  rw [projectRows]
  change (∃ w, pack (x 0,w) ∈ body T) ↔ _
  rw [hT]
  exact ⟨fun ⟨w,h⟩ => ⟨(x 0,w),h,rfl⟩,fun ⟨⟨_,w⟩,h,eq⟩ => by
    dsimp at eq
    subst_vars
    exact ⟨w,h⟩⟩

variable {X : Type u} [TopologicalSpace X] [PolishSpace X]

omit [PolishSpace X] in
lemma canonicalMeas (D : Data X) :
    @Measurable X Baire (borel X) _ (canonical D) ∧ Function.Injective (canonical D) := by
  obtain ⟨h,g,_⟩ := (FastCodes.topology D).2 (canonical D) (by simp)
  exact ⟨h,g⟩

lemma forward (D : Data X) {z : Base} {A : Set X} (h : Presented.Sigma11 z D A) :
    analytic A := by
  let := borel X
  let : BorelSpace X := ⟨rfl⟩
  obtain ⟨P,hP,e⟩ := h
  obtain ⟨T,_,rfl⟩ := (trees z P).mp hP
  let B := pack ⁻¹' body (T Fin.elim0)
  have hb : analytic (Prod.fst '' B) :=
    (analytic_iff_closed _).mpr ⟨B,(closedPaths _).preimage packCont,rfl⟩
  have eq : A = canonical D ⁻¹' (Prod.fst '' B) := by
    ext x
    rw [e,projectRows]
    exact ⟨fun ⟨w,h⟩ => ⟨(_,w),h,rfl⟩, fun ⟨⟨y,w⟩,h,eq⟩ => by
      change y = canonical D x at eq
      subst y
      exact ⟨w,h⟩⟩
  rw [eq]
  exact analytic_preimage (canonicalMeas D).1 hb

lemma borelTest (A : Set X) :
    @MeasurableSet X (borel X) A ↔ analytic A ∧ analytic Aᶜ := by
  let := borel X
  let : BorelSpace X := ⟨rfl⟩
  rw [C02_02.borel_iff,standardAnalytic_iff,standardAnalytic_iff]

theorem effective : Expected.effective.{u} := by
  intro X _ _ D z A
  exact ⟨forward D,fun h => forward D (A := Aᶜ) h,
    fun h => (borelTest A).mpr ⟨forward D h.1,forward D (A := Aᶜ) h.2⟩⟩

def testSet (P : Numbers 3 → Prop) : Set ℕ := {n | ∃ a, num a = n ∧ P a}

lemma test_mem (P : Numbers 3 → Prop) (a : Numbers 3) : num a ∈ testSet P ↔ P a := by
  refine ⟨?_,fun h => ⟨a,rfl,h⟩⟩
  rintro ⟨b,e,h⟩
  have form (x : Numbers 3) : num x = pairT (x 0) (pairT (x 1) (x 2)) := by
    simp [num,List.ofFn_succ,tupleT]
  rw [form,form] at e
  have fst (i j) := (projections i j).1
  have snd (i j) := (projections i j).2
  have h0 := congrArg fstT e
  have h12 := congrArg sndT e
  simp only [fst,snd] at h0 h12
  have h1 := congrArg fstT h12
  have h2 := congrArg sndT h12
  simp only [fst,snd] at h1 h2
  have he : b = a := by
    funext i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
  exact he ▸ h

def reads (Z : Set ℕ) (k : ℕ) (S : Set ℕ) := ∀ n, pairT k n ∈ Z ↔ n ∈ S

lemma columnsExist {ι : Type v} [Countable ι] (B : ι → Set ℕ) :
    ∃ Z : Set ℕ, ∀ i, ∃ k, reads Z k (B i) := by
  obtain ⟨f,hf⟩ := exists_injective_nat ι
  refine ⟨{q | ∃ i, fstT q = f i ∧ sndT q ∈ B i},fun i => ⟨f i,fun n => ?_⟩⟩
  simp only [Set.mem_ofPred_eq,(projections _ _).1,(projections _ _).2,hf.eq_iff]
  simp

lemma bitCongr {S T : Set ℕ} {n m : ℕ} (h : n ∈ S ↔ m ∈ T) :
    characteristic S n = characteristic T m := by
  by_cases hn : n ∈ S
  · simp [characteristic,bit,hn,h.mp hn]
  · simp [characteristic,bit,hn,mt h.mpr hn]

lemma colTree {Z : Set ℕ} {k} {T : Trees 0 1} (h : reads Z k (nodeSet T)) :
    RecursiveFamily (some Z) T := by
  let E : Env ℕ := ⟨fun _ => Z,id⟩
  have c : C E (characteristic (nodeSet T)) := by
    apply ((C.const E k).pair (C.input E)).query.eq
    intro n
    exact bitCongr (h n)
  exact c.program

lemma colTest {Z : Set ℕ} {k} {P : Numbers 3 → Prop} (h : reads Z k (testSet P)) :
    RecursiveTest (r := 0) (m := 3) (some Z) (fun a _ => P a) := by
  let E := ctx (some Z) 3 0
  have c := (((C.const E k).pair (C.input E)).map Primrec.nat_double).query
  obtain ⟨e,he⟩ := c.program
  refine ⟨e,fun a x => ?_⟩
  have g := he (a,x)
  simp only [E,ctx,inputOracle,characteristic,evenBit] at g
  have eq : characteristic Z (pairT k (num a)) = characteristic {_i : ℕ | P a} 0 :=
    bitCongr ((h (num a)).trans (test_mem P a))
  rw [← eq]
  exact g

omit [PolishSpace X] in
lemma parameter {ι : Type v} [Countable ι] (D : Data X) (T : ι → Trees 0 1) :
    ∃ Z : Set ℕ, Recursive (some Z) D ∧ ∀ i, RecursiveFamily (some Z) (T i) := by
  let := D.metric
  let P := fun a : Numbers 3 =>
    dist (D.centers (a 0)) (D.centers (a 1)) < (RationalCodes.rat (a 2) : ℝ)
  let Q := fun a : Numbers 3 =>
    dist (D.centers (a 0)) (D.centers (a 1)) ≤ (RationalCodes.rat (a 2) : ℝ)
  let B : Bool ⊕ ι → Set ℕ := Sum.elim (fun b => if b then testSet P else testSet Q)
    (fun i => nodeSet (T i))
  obtain ⟨Z,h⟩ := columnsExist B
  obtain ⟨_,p⟩ := h (.inl true)
  obtain ⟨_,q⟩ := h (.inl false)
  refine ⟨Z,⟨colTest (P := P) p,colTest (P := Q) q⟩,fun i => ?_⟩
  obtain ⟨_,t⟩ := h (.inr i)
  exact colTree t

theorem simultaneous : Expected.simultaneous.{u,v} := by
  intro X _ _ D ι _ A
  let := borel X
  let : BorelSpace X := ⟨rfl⟩
  let B : ι × Bool → Set X := fun j => if j.2 then A j.1 else (A j.1)ᶜ
  let J := {j // analytic (B j)}
  have codes (j : J) : ∃ T : Trees 0 1, ∀ a x,
      projects T a x ↔ x 0 ∈ canonical D '' B j.val :=
    treeCode (analytic_image (canonicalMeas D).1 j.property)
  choose T ht using codes
  obtain ⟨Z,hZ,hT⟩ := parameter D T
  have back (j : ι × Bool) (hj : analytic (B j)) : Presented.Sigma11 (some Z) D (B j) := by
    let i : J := ⟨j,hj⟩
    refine ⟨projects (T i), (trees _ _).mpr ⟨T i,hT i,rfl⟩,fun x => ?_⟩
    rw [ht]
    exact ⟨fun h => ⟨x,h,rfl⟩,fun ⟨y,hy,e⟩ => (canonicalMeas D).2 e ▸ hy⟩
  refine ⟨Z,hZ,fun i => ?_⟩
  obtain ⟨s,p,d⟩ := effective D (some Z) (A i)
  refine ⟨⟨back (i,true),s⟩,⟨back (i,false),p⟩,⟨fun h => ?_,d⟩⟩
  obtain ⟨h₁,h₂⟩ := (borelTest _).mp h
  exact ⟨back (i,true) h₁,back (i,false) h₂⟩

theorem presentation : Expected.presentation.{u} := by
  intro X _ _ _
  let D : Data X := ⟨TopologicalSpace.completelyMetrizableMetric X,rfl,
    TopologicalSpace.complete_completelyMetrizableMetric X,TopologicalSpace.denseSeq X,
    TopologicalSpace.denseRange_denseSeq X⟩
  obtain ⟨Z,hZ,_⟩ := simultaneous D (fun _ : Unit => ∅)
  exact ⟨D,Z,hZ⟩

end
end PC2D1.FND06.D03_01
