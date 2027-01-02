import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.RetainedPoints
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.D03_11a
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.PartialNames
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.ThinSections

namespace PC2D1.FND06.RetainedPoints
open FND05 Lightface SequenceTrees C05_01 C05_02 FND04.PairData
open D03_01 Analytic C02_01 PartialNames D03_11a
open Presented (Data canonical)
noncomputable section
universe u v
set_option maxHeartbeats 1000000

variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]

private def testsFor (D : Data X) (b : Bool) : Set ℕ :=
  letI := D.metric
  testSet fun a => if b then
    dist (D.centers (a 0)) (D.centers (a 1)) < (RationalCodes.rat (a 2) : ℝ)
    else dist (D.centers (a 0)) (D.centers (a 1)) ≤ (RationalCodes.rat (a 2) : ℝ)

private lemma recOfColumns (D : Data X) {Z : Set ℕ}
    (h : ∀ b, ∃ k, reads Z k (testsFor D b)) : Presented.Recursive (some Z) D := by
  obtain ⟨_,ht⟩ := h true
  obtain ⟨_,hf⟩ := h false
  let := D.metric
  exact ⟨colTest (P := fun a => dist (D.centers (a 0)) (D.centers (a 1)) <
    (RationalCodes.rat (a 2) : ℝ)) ht,
    colTest (P := fun a => dist (D.centers (a 0)) (D.centers (a 1)) ≤
    (RationalCodes.rat (a 2) : ℝ)) hf⟩

private def zip (p q : Baire) : Baire := fun i => pairT (p i) (q i)

private lemma zipInj {p q r s : Baire} (h : zip p q = zip r s) : p = r ∧ q = s := by
  constructor
  · funext i
    simpa [zip,(FND04.Pair.projections _ _).1] using congrArg fstT (congrFun h i)
  · funext i
    simpa [zip,(FND04.Pair.projections _ _).2] using congrArg sndT (congrFun h i)

private lemma pullZip {z : Base} {R : Lightface.Relation 0 1} (h : Sigma11 z R) :
    Sigma11 (m := 0) (r := 2) z (fun _ x => R Fin.elim0 (one (zip (x 0) (x 1)))) :=
  mapSigma h (fun _ _ => Fin.elim0) (fun _ x => one (zip (x 0) (x 1)))
    (C.const _ _) (by apply combine; intro j; exact (parts z 0 2 0).pair (parts z 0 2 1))

variable [MeasurableSpace X] [MeasurableSpace Y] [PolishSpace X] [PolishSpace Y]
  [BorelSpace X] [BorelSpace Y]

omit [PolishSpace X] in
private lemma canonMeas (E : Data X) : Measurable (canonical E) := by
  rw [@BorelSpace.measurable_eq X _ _ _]
  exact (canonicalMeas E).1

private lemma common (E : Data X) (F : Data Y) {P : Set (X × Y)} (hp : MeasurableSet P) :
    ∃ (Z : Set ℕ) (Q : Lightface.Relation 0 2),
      Presented.Recursive (some Z) E ∧ Presented.Recursive (some Z) F ∧
      Delta11 (some Z) Q ∧ ∀ p q, Q Fin.elim0 ![p,q] ↔
        ∃ x y, (x,y) ∈ P ∧ canonical E x = p ∧ canonical F y = q := by
  let f : X × Y → Baire := fun a => zip (canonical E a.1) (canonical F a.2)
  have hm : Measurable f := by
    apply Measurable.of_eval
    intro i
    exact (measurable_of_countable (fun a : ℕ × ℕ => pairT a.1 a.2)).comp
      (((measurable_pi_apply i).comp ((canonMeas E).comp measurable_fst)).prodMk
        ((measurable_pi_apply i).comp ((canonMeas F).comp measurable_snd)))
  have hi : Function.Injective f := by
    intro a b h
    obtain ⟨h₁,h₂⟩ := zipInj h
    exact Prod.ext ((canonicalMeas E).2 h₁) ((canonicalMeas F).2 h₂)
  have hb := (hm.measurableEmbedding hi).measurableSet_image.mpr hp
  obtain ⟨T,ht⟩ := treeCode (analytic_of_borel hb)
  obtain ⟨U,hu⟩ := treeCode (analytic_of_borel hb.compl)
  let B : Bool ⊕ Bool ⊕ Bool → Set ℕ :=
    Sum.elim (testsFor E) (Sum.elim (testsFor F) (fun b => if b then nodeSet T else nodeSet U))
  obtain ⟨Z,h⟩ := columnsExist B
  obtain ⟨_,t⟩ := h (.inr (.inr true))
  obtain ⟨_,s⟩ := h (.inr (.inr false))
  have hT : Sigma11 (some Z) (projects T) := (trees _ _).mpr ⟨T,colTree t,rfl⟩
  have hU : Sigma11 (some Z) (projects U) := (trees _ _).mpr ⟨U,colTree s,rfl⟩
  refine ⟨Z,_,recOfColumns E (fun b => h (.inl b)),recOfColumns F (fun b => h (.inr (.inl b))),
    ⟨pullZip hT,FastCodes.sigmaEq (pullZip hU) ?_⟩,?_⟩
  · intro a x
    exact (hu Fin.elim0 (one (zip (x 0) (x 1)))).trans
      (not_congr (ht Fin.elim0 (one (zip (x 0) (x 1))))).symm
  · intro p q
    rw [ht]
    change zip p q ∈ f '' P ↔ _
    constructor
    · rintro ⟨⟨x,y⟩,hxy,e⟩
      exact ⟨x,y,hxy,zipInj e⟩
    · rintro ⟨x,y,hxy,rfl,rfl⟩
      exact ⟨(x,y),hxy,rfl⟩

/-- Each finite tree test reads a countable-valued measurable tuple. -/
private lemma analyticFormula {z : Base} {r : ℕ} {R : Lightface.Relation 1 r}
    (h : Sigma11 z R) (e : X → ℕ) (he : Measurable e)
    (f : X → Reals r) (hf : ∀ j, Measurable fun x => f x j) :
    analytic {x | R (one (e x)) (f x)} := by
  obtain ⟨T,_,rfl⟩ := (trees _ _).mp h
  let g (p : X × Baire) := rows (Fin.cons p.2 (f p.1) : Reals (r+1))
  let B (n : ℕ) : Set (X × Baire) :=
    {p | SequenceTrees.initial (g p) n ∈ (T (one (e p.1))).val}
  have hb (n : ℕ) : MeasurableSet (B n) := by
    let A : Set (ℕ × (Fin n → Numbers (r+1))) :=
      {a | List.ofFn a.2 ∈ (T (one a.1)).val}
    have hA := (Set.to_countable A).measurableSet
    have hg : Measurable (fun p : X × Baire => fun i : Fin n => g p i.val) := by
      apply Measurable.of_eval
      intro i
      apply Measurable.of_eval
      intro j
      cases j using Fin.cases with
      | zero => exact (measurable_pi_apply i.val).comp measurable_snd
      | succ j => exact (measurable_pi_apply i.val).comp ((hf j).comp measurable_fst)
    exact hA.preimage ((he.comp measurable_fst).prodMk hg)
  have eq : {x | projects T (one (e x)) (f x)} = Prod.fst '' (⋂ n, B n) := by
    ext x
    constructor
    · rintro ⟨w,hw⟩
      exact ⟨(x,w),Set.mem_iInter.mpr hw,rfl⟩
    · rintro ⟨⟨x,w⟩,h,rfl⟩
      exact ⟨w,Set.mem_iInter.mp h⟩
  rw [eq]
  exact analytic_projection (analytic_of_borel (MeasurableSet.iInter hb))

private lemma indexAnalytic {z : Base} {E : Data X} {D : Set (X × ℕ)}
    (h : IndexSigma z (canonical E) D) : analytic D := by
  obtain ⟨R,hr,h⟩ := h
  rw [show D = {p : X × ℕ | R (one p.2) (one (canonical E p.1))} from
    Set.ext fun p => h p.1 p.2]
  exact analyticFormula hr Prod.snd measurable_snd _ (fun _ => (canonMeas E).comp measurable_fst)

private def cmp (z : Base) (E : Data X) (F : Data Y) (b : Prop) : Set (X × ℕ × Y) :=
  {p | ∃ w, run z p.2.1 (canonical E p.1) w ∧ (w = canonical F p.2.2 ↔ b)}

private lemma cmpAnalytic (z : Base) (E : Data X) (F : Data Y) (b : Prop) :
    analytic (cmp z E F b) := by
  apply analyticFormula (comparison (m := 0) (r := 2) z 0 1 b).2
    (fun p : X × ℕ × Y => p.2.1) (measurable_fst.comp measurable_snd)
    (fun p => ![canonical E p.1,canonical F p.2.2])
  intro j
  fin_cases j
  · exact (canonMeas E).comp measurable_fst
  · exact (canonMeas F).comp (measurable_snd.comp measurable_snd)

private def allowed (z : Base) (E : Data X) (F : Data Y) (P : Set (X × Y)) :
    Set (X × ℕ) :=
  {p | ∃ y, (p.1,y) ∈ P ∧ value z p.2 (canonical E p.1) (canonical F y)}

omit [PolishSpace X] [PolishSpace Y] [MeasurableSpace X] [MeasurableSpace Y]
    [BorelSpace X] [BorelSpace Y] in
private lemma allowedPi {z : Base} {E : Data X} {F : Data Y} {P : Set (X × Y)}
    {Q : Lightface.Relation 0 2} (hq : Pi11 z Q)
    (h : ∀ p q, Q Fin.elim0 ![p,q] ↔
      ∃ x y, (x,y) ∈ P ∧ canonical E x = p ∧ canonical F y = q) :
    IndexSigma z (canonical E) (allowed z E F P)ᶜ := by
  have hs : Pi11 (m := 1) (r := 2) z (fun _ x => Q Fin.elim0 ![x 1,x 0]) := by
    apply mapSigma hq (fun _ _ => Fin.elim0) (fun _ x => ![x 1,x 0]) (C.const _ _)
    apply combine
    intro j
    fin_cases j
    · exact parts z 1 2 1
    · exact parts z 1 2 0
  refine ⟨_,valuePi (m := 0) (r := 1) 0 hs,?_⟩
  intro x e
  apply not_congr
  change (_ ↔ ∃ w, value z e (canonical E x) w ∧ Q Fin.elim0 ![canonical E x,w])
  constructor
  · rintro ⟨y,hp,hv⟩
    exact ⟨_,hv,(h _ _).mpr ⟨x,y,hp,rfl,rfl⟩⟩
  · rintro ⟨w,hv,hw⟩
    obtain ⟨a,y,hp,ha,rfl⟩ := (h _ _).mp hw
    obtain rfl := (canonicalMeas E).2 ha
    exact ⟨y,hp,hv⟩

private lemma restrictBorel {D G A B : Set X} (hd : MeasurableSet D)
    (ha : analytic A) (hb : analytic B) (hs : G ⊆ D)
    (h : ∀ x ∈ D, (x ∈ G ↔ x ∈ A) ∧ (x ∉ G ↔ x ∈ B)) : MeasurableSet G := by
  have aux {S : Set X} (ht : analytic S) : standardAnalytic (D ∩ S) := by
    let U : Bool → Set X := fun b => if b then D else S
    have he : D ∩ S = ⋂ b, U b := by ext; simp [U,and_comm]
    rw [he,standardAnalytic_iff]
    exact analytic_iInter (by rintro (_|_); exact ht; exact analytic_of_borel hd)
  have dis : Disjoint (D ∩ A) (D ∩ B) := by
    apply Set.disjoint_left.mpr
    exact fun x hx hy => (h x hx.1).2.mpr hy.2 ((h x hx.1).1.mpr hx.2)
  obtain ⟨C,hc,hac,hcb⟩ := C02_02.separation (aux ha) (aux hb) dis
  have eq : G = D ∩ C := by
    ext x
    refine ⟨fun hx => ⟨hs hx,hac ⟨hs hx,(h x (hs hx)).1.mp hx⟩⟩,fun hx => ?_⟩
    exact Classical.byContradiction fun hn =>
      Set.disjoint_left.mp hcb hx.2 ⟨hx.1,(h x hx.1).2.mp hn⟩
  rw [eq]
  exact hd.inter hc

private def graphOf (z : Base) (E : Data X) (F : Data Y) (D : Set (X × ℕ)) :
    Set (X × ℕ × Y) :=
  {p | (p.1,p.2.1) ∈ D ∧ value z p.2.1 (canonical E p.1) (canonical F p.2.2)}

private lemma graphBorel {z : Base} {E : Data X} {F : Data Y} {P : Set (X × Y)}
    {D : Set (X × ℕ)} (hd : MeasurableSet D) (hs : D ⊆ allowed z E F P) :
    MeasurableSet (graphOf z E F D) := by
  have hm : MeasurableSet {p : X × ℕ × Y | (p.1,p.2.1) ∈ D} :=
    hd.preimage (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  apply restrictBorel hm (cmpAnalytic z E F True) (cmpAnalytic z E F False) (fun _ h => h.1)
  rintro ⟨x,e,y⟩ (hx : (x,e) ∈ D)
  obtain ⟨a,_,ha⟩ := hs hx
  have hv : V z e (canonical E x) := ha.1
  constructor
  · constructor
    · intro h
      exact ⟨_,h.2.2,iff_true_intro rfl⟩
    · rintro ⟨w,hw,he⟩
      exact ⟨hx,hv,(he.mpr trivial) ▸ hw⟩
  · constructor
    · intro hn
      refine ⟨canonical F a,ha.2,iff_false_intro fun he => hn ⟨hx,?_⟩⟩
      rw [← he]
      exact ha
    · rintro ⟨w,hw,he⟩ h
      exact he.mp ((defined hv).unique ⟨hv,hw⟩ h.2)

theorem retained : Expected.retained.{u,v} := by
  classical
  intro X Y _ _ _ _ P hp hc
  by_cases hn : Nonempty X ∧ Nonempty Y
  case neg =>
    refine ⟨∅,∅,MeasurableSet.empty,MeasurableSet.empty,?_,?_,?_,fun x y => (hn ⟨x,y⟩).elim⟩
    · intro x e
      exact ⟨fun h => h.elim,fun ⟨_,h,_⟩ => h⟩
    · exact fun _ _ _ h => h.elim
    · exact fun x y _ => (hn ⟨⟨x⟩,⟨y⟩⟩).elim
  let := upgradeStandardBorel X
  let := upgradeStandardBorel Y
  obtain ⟨nx,ny⟩ := hn
  obtain ⟨E,_,_⟩ := presentation X
  obtain ⟨F,_,_⟩ := presentation Y
  obtain ⟨Z,Q,hE,hF,hq,h⟩ := common E F hp
  let z : Base := some Z
  have eq (x : X) (y : Y) : (x,y) ∈ P ↔ Q Fin.elim0 ![canonical E x,canonical F y] := by
    rw [h]
    refine ⟨fun hp => ⟨x,y,hp,rfl,rfl⟩,?_⟩
    rintro ⟨a,b,hab,ha,hb⟩
    rwa [← (canonicalMeas E).2 ha,← (canonicalMeas F).2 hb]
  have cov : Covers P (allowed z E F P) (cmp z E F False) := by
    intro x y hy
    have hh := ThinSections.sections z E F (.inl hF) (fun a b => (a,b) ∈ P)
      ⟨Q,hq.1,fun a b => by
        rw [eq]
        have he : Fin.cons (canonical E a) (fun _ : Fin 1 => canonical F b) =
            ![canonical E a,canonical F b] := by funext i; fin_cases i <;> rfl
        rw [he]⟩ x (hc x) y hy
    obtain ⟨e,he⟩ := ((enumeration z (canonical E x)).2 (canonical F y)).mp hh
    refine ⟨e,⟨y,hy,he⟩,?_⟩
    rintro ⟨w,hw,hw'⟩
    exact hw'.mp ((defined he.1).unique ⟨he.1,hw⟩ he)
  obtain ⟨D,hs,hd,hd',hc'⟩ := effectiveShrink z E F (.inl hE) (.inl hF)
    P (allowed z E F P) (cmp z E F False) ⟨Q,hq.1,eq⟩ (allowedPi hq.2 h)
    ⟨_,(comparison (m := 0) (r := 2) z 0 1 False).2,fun _ _ _ => Iff.rfl⟩ cov
  have hm : MeasurableSet D := by
    rw [C02_02.borel_iff,standardAnalytic_iff,standardAnalytic_iff]
    exact ⟨indexAnalytic hd,indexAnalytic hd'⟩
  refine ⟨D,graphOf z E F D,hm,graphBorel hm hs,?_,?_,?_,?_⟩
  · intro x e
    constructor
    · intro hx
      obtain ⟨a,_,ha⟩ := hs hx
      exact ⟨a,⟨hx,ha⟩,fun y hy => (canonicalMeas F).2 ((defined ha.1).unique hy.2 ha)⟩
    · exact fun ⟨_,hy,_⟩ => hy.1
  · intro x e y hy
    obtain ⟨a,hp',ha⟩ := hs hy.1
    have he : y = a := (canonicalMeas F).2 ((defined ha.1).unique hy.2 ha)
    exact ⟨hy.1,he.symm ▸ hp'⟩
  · intro x y hy
    obtain ⟨e,he,hr⟩ := hc' x y hy
    obtain ⟨a,_,ha⟩ := hs he
    have heq : canonical F a = canonical F y :=
      Classical.byContradiction fun hne => hr ⟨_,ha.2,iff_false_intro hne⟩
    refine ⟨e,he,?_⟩
    rw [← heq]
    exact ha
  · exact fun _ _ => ⟨inferInstance,inferInstance,inferInstance,inferInstance,
      inferInstance,inferInstance,E,F,Z,Q,hE,hF,hq,eq,fun _ _ _ => Iff.rfl⟩

end
end PC2D1.FND06.RetainedPoints
