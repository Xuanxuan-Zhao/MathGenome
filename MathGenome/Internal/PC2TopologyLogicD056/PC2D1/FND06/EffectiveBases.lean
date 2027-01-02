import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.EffectiveBases
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.C01_03
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.D03_01
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.C05_04
import Batteries.Tactic.OpenPrivate

namespace PC2D1.FND06.EffectiveBases
open FND05 Lightface SequenceTrees C05_01 C05_02 Oracle BorelSyntax FND04.PairData
open FND04.Pair FastCodes StringCodes
open private evenBit from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.TreeNormalForm
open private flagEq cyl assignmentIff represent formula formulaEq payload payloadPR from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.BorelTruth
noncomputable section
universe u
set_option maxHeartbeats 1200000

variable {s : Set Baire} {k : ℕ} {z : Base}

lemma inj : Function.Injective (@pack s k) := by
  intro x y h
  have e := congrArg (columns 0 k) h
  unfold pack real at e
  rw [(unpack _ _).2,(unpack _ _).2] at e
  exact funext fun i => Subtype.ext (congrFun e i)

lemma cont : Continuous (@pack s k) := by
  apply continuous_pi
  intro i
  by_cases h : 0 < k
  · simpa [pack,real,interleave,h,Function.comp_def] using
      (continuous_apply (i/k) : Continuous (fun p : Baire => p (i/k))).comp
        (continuous_subtype_val.comp (continuous_apply (A := fun _ : Fin k => s)
          ⟨i%k,Nat.mod_lt _ h⟩))
  · simp [pack,real,interleave,h,continuous_const]

lemma parameter {ι : Type} [Countable ι] (B : ι → Set Baire) (h : ∀ i, MeasurableSet (B i)) :
    ∃ p : Set ℕ, ∀ i, Delta11 (some p) (reals (B i)) := by
  let U (j : ι × Bool) := if j.2 then B j.1 else (B j.1)ᶜ
  have hu (j) : MeasurableSet (U j) := by
    unfold U
    split
    · exact h _
    · exact (h _).compl
  choose T ht using fun j => D03_01.treeCode (C02_01.analytic_of_borel (hu j))
  obtain ⟨p,hp⟩ := D03_01.columnsExist (fun j => nodeSet (T j))
  have a (j) : Sigma11 (some p) (reals (U j)) := by
    obtain ⟨_,r⟩ := hp j
    exact sigmaEq (fromTree (T j) (D03_01.colTree r)) (ht j)
  exact ⟨p,fun i => ⟨a (i,true),a (i,false)⟩⟩

theorem presentation : Expected.presentation.{u} := by
  intro X _ _ E hE
  obtain ⟨s,hs,f,hf,hb⟩ := C01_03.closed_baire_bijection X
  have : PolishSpace s := hs.polishSpace
  have hm (n) := (cont (s := s) (k := n)).measurableEmbedding inj
  let B : ℕ ⊕ Option Bool → Set Baire := Sum.elim
    (fun n => Set.range (@pack s n))
    (fun o => match o with
      | none => s
      | some true => pack '' edge f E
      | some false => pack '' (edge f E)ᶜ)
  have he : MeasurableSet (edge f E) := by
    let := borel (X × X)
    let : BorelSpace (X × X) := ⟨rfl⟩
    have g : Continuous (fun x : Power s 2 => (f (x 0),f (x 1))) :=
      (hf.comp (continuous_apply 0)).prodMk (hf.comp (continuous_apply 1))
    exact g.measurable hE
  have h (j) : MeasurableSet (B j) := by
    rcases j with n|(_|(_|_))
    · exact (hm n).measurableSet_range
    · exact hs.measurableSet
    · exact (hm 2).measurableSet_image.mpr he.compl
    · exact (hm 2).measurableSet_image.mpr he
  obtain ⟨p,hp⟩ := parameter B h
  exact ⟨s,hs,f,hf,hb,p,fun n => hp (.inl n),hp (.inr none),
    hp (.inr (some true)),hp (.inr (some false))⟩

lemma pullSigma {m r n t} {P : Lightface.Relation n t} (hp : Sigma11 z P)
    (u : Args m r → Numbers n) (v : Args m r → Reals t)
    (hu : N z (fun a => num (u a))) (hv : ∀ j, RC (ctx z m r) (fun a => v a j)) :
    Sigma11 (m := m) (r := r) z (fun a x => P (u (a,x)) (v (a,x))) := by
  obtain ⟨e,he⟩ := hu.program
  obtain ⟨d,hd⟩ := C.program (combine (x := v) hv)
  exact sigmaPre (fun a x => u (a,x)) (fun a x => v (a,x))
    ⟨⟨e,fun a x => he (a,x)⟩,⟨d,fun a x i => hd ((a,x),i)⟩⟩ hp

lemma indexed (z : Base) (A : Set Baire) :
    Sigma11 z (reals A) ↔ ∃ e, sectionAt z e = A := by
  obtain ⟨h,g⟩ := universality.1 0 1 z
  constructor
  · intro ha
    obtain ⟨e,p⟩ := g _ ha
    exact ⟨e,Set.ext fun x => (p Fin.elim0 (fun _ => x)).symm⟩
  rintro ⟨e,rfl⟩
  exact pullSigma (m := 0) (r := 1) h (fun _ => Fin.cons e Fin.elim0)
    (fun a _ => a.2 0) (C.const _ _) (fun _ => parts z _ _ 0)

lemma legalPi (z : Base) : Pi11 z (integers {i | legal z i}) := by
  have t (f : ℕ → ℕ) (hf : Primrec f) :
      Sigma11 (m := 1) (r := 1) z (fun a x => x 0 ∈ sectionAt z (f (a 0))) := by
    apply pullSigma (m := 1) (r := 1) (universality.1 0 1 z).1
      (fun a => Fin.cons (f (a.1 0)) Fin.elim0) (fun a _ => a.2 0)
    · exact (hdHead.map hf).cons (a := fun _ => (Fin.elim0 : Numbers 0)) (C.const _ _)
    · exact fun _ => parts _ _ _ 0
  apply sigmaEq (projection z _ (finite z _ _ (t _ fstT_pr) (t _ sndT_pr)).1)
  intro a x
  simp [integers,legal,Set.disjoint_left]

def select {k n : ℕ} (j : Fin n → Fin k) (y : Baire) : Baire :=
  real (fun i => columns 0 k y (j i))

lemma selectPack {n : ℕ} (j : Fin n → Fin k) (v : Power s k) :
    select j (pack v) = pack (v ∘ j) := by
  unfold select pack real
  rw [(unpack _ _).2]
  rfl

lemma selectGraph {n : ℕ} (j : Fin n → Fin k) (z : Base) :
    Sigma11 (m := 0) (r := 2) z (fun _ x => select j (x 0) = x 1) := by
  let E := ctx z 1 2
  have c : RC E (fun a => select j (a.2 0)) := by
    apply combine (x := fun a : Args 1 2 => fun i => columns 0 k (a.2 0) (j i))
    intro b
    have i := ((C.last E).bin (C.const _ k) Primrec.nat_mul).bin
      (C.const _ (j b).val) Primrec.nat_add
    simpa only [RC,columns,address,Nat.zero_add] using
      (C.pull (D := E.more) (parts z 1 2 0) (fun a => (a.1,a.2*k+(j b).val)) (fun _ => rfl)
        ((C.input E).lift.pair i))
  have h : A z (fun a : Args 0 2 => ∀ i, select j (a.2 0) i = a.2 1 i) := by
    apply allA
    exact relA Primrec.eq (c.atIndex hdHead) ((parts z 1 2 1).atIndex hdHead)
  exact sigmaArith (h.iff (Q := fun a => select j (a.2 0) = a.2 1) fun _ => funext_iff.symm)

lemma projectCoordinates {n : ℕ} (j : Fin n → Fin k) (A : Set (Power s k)) (ha : basic z A) :
    basic z ((fun v => v ∘ j) '' A) := by
  have p := pullSigma (m := 0) (r := 2) ha (fun _ => Fin.elim0)
    (fun a _ => a.2 0) (C.const _ _) (fun _ => parts z 0 2 0)
  apply sigmaEq (projection z _ (finite z _ _ p (selectGraph j z)).1)
  intro a x
  change (∃ y : Baire, y ∈ pack '' A ∧ select j y = x 0) ↔ _
  constructor
  · rintro ⟨_,⟨v,hv,rfl⟩,eq⟩
    exact ⟨_,⟨v,hv,rfl⟩,(selectPack j v).symm.trans eq⟩
  · rintro ⟨_,⟨v,hv,rfl⟩,eq⟩
    exact ⟨_,⟨v,hv,rfl⟩,(selectPack j v).trans eq⟩

theorem topology : Expected.topology := by
  intro z s hd k
  have h (A B : Set (Power s k)) (ha : basic z A) (hb : basic z B) : basic z (A ∩ B) := by
    unfold basic
    rw [Set.image_inter inj]
    exact (finite z _ _ ha hb).1
  refine ⟨?_,?_,h,projectCoordinates (@Fin.succ k),?_⟩
  · apply (Set.countable_range (fun e => (@pack s k) ⁻¹' sectionAt z e)).mono
    intro A ha
    obtain ⟨e,he⟩ := (indexed z _).mp ha
    exact ⟨e,by dsimp only; rw [he,Set.preimage_image_eq _ inj]⟩
  · have t := @TopologicalSpace.isTopologicalBasis_of_subbasis_of_inter
      (Power s k) (tau z s k) (basis z s k) rfl (fun A ha B hb => h A B ha hb)
    have u : Set.univ ∈ basis z s k := by
      change basic z Set.univ
      unfold basic
      rw [Set.image_univ]
      exact (hd k).1
    rwa [Set.insert_eq_of_mem u] at t
  · intro A ha
    unfold basic
    rw [inj.injOn.image_iInter_eq]
    apply sigmaEq (((C05_01.numbers z _).1 ha).2)
    intro a x
    simp [reals]

variable {m : ℕ} {D : ℕ → SyntaxTree} {K L : ℕ → ℕ}

def Printed (z : Base) (D : ℕ → SyntaxTree) (K L : ℕ → ℕ) :=
  ∀ i, computes (K i) (oracle z) (characteristic (code '' (D i).tree.val)) ∧
    computes (L i) (oracle z) (fun q => encode false ((D i).label (decode q)))

lemma baseRun {e f g : Args m 2 → ℕ} (he : N z e) (hf : N z f)
    (p : ∀ a, g a ∈ phi (e a) (oracle z) (f a)) : N z g := by
  apply he.simulate (Y := fun _ => oracle z) hf _ p
  apply ((C.last (ctx z m 2)).map Primrec.nat_double).query.eq
  intro a
  simp only [Env.more,ctx,inputOracle,characteristic,evenBit]

lemma nodeA (p : Printed z D K L) (hk : Primrec K) {e f : Args m 2 → ℕ}
    (he : N z e) (hf : N z f) :
    A z (fun a => decode (f a) ∈ (D (e a)).tree.val) := by
  have h : N z (fun a => characteristic (code '' (D (e a)).tree.val) (f a)) :=
    baseRun (he.map hk) hf (fun a => (p _).1 _)
  exact (relA Primrec.eq h (C.const _ 1)).iff fun _ => flagEq _ _

lemma cylinderA {f : Args m 2 → ℕ} (hf : N z f) :
    A z (fun a => a.2 1 ∈ cylinder (decode (f a))) := by
  have h : A z (fun a => ∀ i, i < length (f a) → a.2 1 i = read (f a) i) := by
    apply allA
    exact (relA Primrec.nat_lt hdHead ((up hf).map length_pr)).imp
      (relA Primrec.eq ((parts z _ 2 1).atIndex hdHead) ((up hf).bin hdHead read_pr))
  exact h.iff fun a => by simpa only [code_decode] using cyl (a.2 1) (decode (f a))

lemma children (p : Printed z D K L) (hk : Primrec K) {e f : Args m 2 → ℕ}
    (he : N z e) (hf : N z f) :
    A z (fun a => rule (D (e a)).tree (a.2 1) (BorelTruth.nodes (a.2 0)) (decode (f a)) .union) ∧
    A z (fun a => rule (D (e a)).tree (a.2 1) (BorelTruth.nodes (a.2 0)) (decode (f a)) .inter) := by
  have t : Primrec (fun i => code [i]) := cons_pr.comp .id (.const 0)
  have q : N z (fun a : Args (m+1) 2 => code (decode (f (drop a)) ++ [a.1 0])) :=
    ((up hf).bin (hdHead.map t) concat_pr).eq fun a => by simp [concat]
  have h := nodeA p hk (up he) q
  have v := relA Primrec.eq ((parts z _ 2 0).atIndex q) (C.const _ 1)
  constructor
  · unfold rule
    apply exA
    simpa only [decode_code,BorelTruth.nodes,drop,Set.mem_ofPred_eq] using h.and v
  · unfold rule
    apply allA
    simpa only [decode_code,BorelTruth.nodes,drop,Set.mem_ofPred_eq] using h.imp v

lemma disjA {P Q : Args m 2 → Prop} (h : A z P) (g : A z Q) :
    A z (fun a => P a ∨ Q a) :=
  (h.not.imp g).iff fun _ => by tauto

lemma ruleA (p : Printed z D K L) (hk : Primrec K) (hl : Primrec L)
    {e f : Args m 2 → ℕ} (he : N z e) (hf : N z f) :
    A z (fun a => rule (D (e a)).tree (a.2 1) (BorelTruth.nodes (a.2 0))
      (decode (f a)) ((D (e a)).label (decode (f a)))) := by
  let l := fun a => encode false ((D (e a)).label (decode (f a)))
  have u : N z l := baseRun (he.map hl) hf (fun a => (p _).2 _)
  have lab (b : Bool) : N z (fun a => 4 + 2 * code (decode (payload (l a))) + b.toNat) := by
    simp only [code_decode]
    exact (u.map payloadPR).map (Primrec.nat_add.comp
      (Primrec.nat_add.comp (.const 4) (Primrec.nat_mul.comp (.const 2) .id)) (.const _))
  have d := cylinderA (u.map payloadPR)
  obtain ⟨hu,hi⟩ := children p hk he hf
  have h : A z (fun a => formula false (l a)
      (rule (D (e a)).tree (a.2 1) (BorelTruth.nodes (a.2 0)) (decode (f a)) .union)
      (rule (D (e a)).tree (a.2 1) (BorelTruth.nodes (a.2 0)) (decode (f a)) .inter)
      (a.2 1 ∈ cylinder (decode (payload (l a))))) :=
    disjA ((relA Primrec.eq u (C.const _ _)).and hu)
      (disjA ((relA Primrec.eq u (C.const _ _)).and hi)
      (disjA ((relA Primrec.eq u (lab false)).and d)
      (disjA ((relA Primrec.eq u (lab true)).and d.not) (relA Primrec.eq u (C.const _ _)))))
  exact h.iff fun a => formulaEq false (D (e a)) _ _ _ _

lemma testSigma (p : Printed z D K L) (hk : Primrec K) (hl : Primrec L) (b : Prop) :
    Sigma11 z (test D b) := by
  have h : A z (fun a : Args 1 2 => Assignment (D (a.1 0)) (a.2 1) (BorelTruth.nodes (a.2 0))) := by
    have h : A z (fun a : Args 1 2 => ∀ i, a.2 0 i = 1 ↔
        decode i ∈ (D (a.1 0)).tree.val ∧ rule (D (a.1 0)).tree (a.2 1)
          (BorelTruth.nodes (a.2 0)) (decode i) ((D (a.1 0)).label (decode i))) := by
      apply allA
      exact (relA Primrec.eq ((parts z _ 2 0).atIndex hdHead) (C.const _ 1)).both
        ((nodeA p hk (up hdHead) hdHead).and (ruleA p hk hl (up hdHead) hdHead))
    exact h.iff fun _ => assignmentIff _ _ _
  have t : A z (fun a : Args 1 2 => [] ∈ BorelTruth.nodes (a.2 0)) :=
    relA Primrec.eq ((parts z 1 2 0).atIndex (C.const _ (code []))) (C.const _ 1)
  have c : A z (fun _ : Args 1 2 => b) := atomA (C.const _ (truth b))
  refine ⟨_,h.and (t.both c),fun a x => ?_⟩
  constructor
  · rintro ⟨A,hA,r⟩
    obtain ⟨y,rfl⟩ := represent A
    exact ⟨y,hA,r⟩
  · rintro ⟨y,hy,r⟩
    exact ⟨BorelTruth.nodes y,hy,r⟩

lemma testCorrect {i : ℕ} (h : Valid z (D i)) (a : Numbers 1) (e : a 0 = i)
    (x : Reals 1) (b : Prop) : test D b a x ↔ (x 0 ∈ denotes ⟨D i,h⟩ ↔ b) := by
  obtain ⟨A,hA,u⟩ := BorelTruth.unique (z := z) ⟨D i,h⟩ (x 0)
  unfold test
  rw [e]
  have t : x 0 ∈ denotes ⟨D i,h⟩ ↔ [] ∈ A := by
    constructor
    · rintro ⟨B,hB,r⟩
      exact u B hB ▸ r
    · exact fun r => ⟨A,hA,r⟩
  rw [t]
  constructor
  · rintro ⟨B,hB,r⟩
    exact u B hB ▸ r
  · exact fun r => ⟨A,hA,r⟩

def univTree (z : Base) (i : ℕ) := family z 1 (fun _ => i) (@num 0)

lemma treeSection (z : Base) (i : ℕ) :
    BorelSeparator.proj (univTree z i) = sectionAt z i := by
  ext x
  unfold BorelSeparator.proj univTree sectionAt universal
  simp only [Set.mem_ofPred_eq,projectEq,Fin.cons_zero,Fin.tail_cons]

theorem coding : Expected.coding := by
  obtain ⟨g,hg,h⟩ := specializeTree 0 1
  obtain ⟨k,l,hk,hl,sep⟩ := BorelSeparator.separate
  let K := fun i => k (g (fstT i)) (g (sndT i))
  let L := fun i => l (g (fstT i)) (g (sndT i))
  have pk : Primrec K := hk.comp (hg.comp fstT_pr) (hg.comp sndT_pr)
  have pl : Primrec L := hl.comp (hg.comp fstT_pr) (hg.comp sndT_pr)
  refine ⟨indexed,legalPi,K,L,pk,pl,fun z => ?_⟩
  have make (i : ℕ) := sep z (univTree z (fstT i)) (univTree z (sndT i)) _ _
    (h _ z) (h _ z)
  simp only [treeSection] at make
  choose D hd using make
  have p : Printed z D K L := fun i => ⟨(hd i).1,(hd i).2.1⟩
  refine ⟨D,p,testSigma p pk pl,fun i hi => ?_,fun A => ?_⟩
  · obtain ⟨v,a,b⟩ := (hd i).2.2 hi
    exact ⟨v,a,b,testCorrect v⟩
  constructor
  · rintro ⟨ha,hb⟩
    obtain ⟨e,he⟩ := (indexed z A).mp ha
    obtain ⟨d,hd'⟩ := (indexed z Aᶜ).mp hb
    have hi : legal z (pairT e d) := by
      unfold legal
      rw [(projections _ _).1,(projections _ _).2,he,hd']
      exact disjoint_compl_right
    obtain ⟨v,left,right⟩ := (hd _).2.2 hi
    rw [(projections _ _).1,he] at left
    rw [(projections _ _).2,hd'] at right
    refine ⟨_,hi,v,Set.Subset.antisymm ?_ left⟩
    intro x hx
    by_contra hn
    exact Set.disjoint_left.mp right hx hn
  · rintro ⟨i,_,v,rfl⟩
    exact BorelTruth.delta ⟨D i,v⟩

/-- Specialize the uniform compiler to packed basic sets. Its index is just
the pairing of the input indices, independently of the disjointness proof. -/
lemma separateBasic (p : ∀ i, legal z i → ∃ h : Valid z (D i),
      sectionAt z (fstT i) ⊆ denotes ⟨D i,h⟩ ∧ Disjoint (denotes ⟨D i,h⟩) (sectionAt z (sndT i)) ∧
      ∀ a : Numbers 1, a 0 = i → ∀ x : Reals 1, ∀ b : Prop,
        test D b a x ↔ (x 0 ∈ denotes ⟨D i,h⟩ ↔ b))
    {A B : Set (Power s k)} {e d : ℕ} (ha : sectionAt z e = pack '' A)
    (hb : sectionAt z d = pack '' B) (h : Disjoint A B) :
    legal z (pairT e d) ∧ ∃ v : Valid z (D (pairT e d)),
      A ⊆ pack ⁻¹' denotes ⟨_,v⟩ ∧ Disjoint (pack ⁻¹' denotes ⟨_,v⟩) B := by
  have u : legal z (pairT e d) := by
    unfold legal
    rw [(projections _ _).1,(projections _ _).2,ha,hb]
    exact Set.disjoint_image_of_injective inj h
  obtain ⟨v,l,r,_⟩ := p _ u
  rw [(projections _ _).1,ha] at l
  rw [(projections _ _).2,hb] at r
  exact ⟨u,v,fun x hx => l ⟨x,hx,rfl⟩,Set.disjoint_left.mpr
    fun x hx hy => Set.disjoint_left.mp r hx ⟨x,hy,rfl⟩⟩
end
end PC2D1.FND06.EffectiveBases
