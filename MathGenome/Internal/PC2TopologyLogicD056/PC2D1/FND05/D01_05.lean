import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.D01_05
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.SplitInjury
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.C03_04
import Batteries.Tactic.OpenPrivate

namespace PC2D1.FND05.D01_05
open Oracle OracleBlocks Enumeration FND04 PairData Pair
open private queryAt from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.DegreeOrder
open private indexOf from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.C02_01
open private emptyEval from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.RelativeEnumeration
noncomputable section

variable {A B C D X : Set ℕ}

theorem bottomLE (X : Set ℕ) : turingLE ∅ X := by
  obtain ⟨e,h⟩ := basic.1 _ (Primrec.const 0)
  exact ⟨e,fun x => by simp [h,characteristic,bit]⟩

theorem jumpMono (h : turingLE A B) : turingLE (jump A) (jump B) := by
  obtain ⟨d,hd⟩ := h
  obtain ⟨u,hu⟩ := C03_02.diagonalIndex
  obtain ⟨f,hf,_,he⟩ := C03_02.freezeInput
  obtain ⟨k,_,hk⟩ := OraclePrograms.substitution
  apply queryAt (hf.comp (.const (k d u)) Primrec.id)
  intro x
  change (phi (f (k d u) x) B (f (k d u) x)).Dom ↔ (phi x A x).Dom
  rw [he,hk d u B A hd,hu]

theorem lowOfFlag {g : ℕ → ℕ → ℕ} (hg : Primrec₂ g)
    (hc : C03_04.converges g (characteristic (jump A))) : Low A := by
  refine ⟨(C03_04.limitLemma.1 ∅ _).mpr ⟨g,?_,hc⟩,jumpMono (bottomLE A)⟩
  obtain ⟨e,he⟩ := basic.1 _ (hg.comp fstT_pr sndT_pr)
  exact ⟨e,fun x s => by simp [he]⟩

theorem relativeCE (ha : CE A) (X : Set ℕ) : enumerable A X := by
  obtain ⟨e,rfl⟩ := ha
  obtain ⟨k,_,hk⟩ := OraclePrograms.ordinary
  apply (RelativeEnumeration.presentations _ _).1.mpr
  refine ⟨k e,?_⟩
  ext x
  change (eval (k e) (full X) x).Dom ↔ (Register.phi e x).Dom
  rw [(hk e).2]

theorem enumUnion (ha : enumerable A X) (hb : enumerable B X) :
    enumerable (A ∪ B) X := by
  obtain ⟨e,f,hf,fa⟩ := ha
  obtain ⟨d,g,hg,gb⟩ := hb
  have hp := pairT_pr.comp (Primrec.ite (Primrec.eq.comp fstT_pr (.const 0))
    (.const e) (.const d)) sndT_pr
  obtain ⟨u,hu⟩ := ((Generated.pr _ hp).bind generatedInterpreter).uniform
  refine ⟨u,fun n => if fstT n = 0 then f (sndT n) else g (sndT n),?_,?_⟩
  · intro n
    by_cases h : fstT n = 0
    · simpa [hu,h] using hf (sndT n)
    · simpa [hu,h] using hg (sndT n)
  · intro x
    rw [Set.mem_union,fa,gb]
    constructor
    · rintro (⟨s,hs⟩|⟨s,hs⟩)
      · exact ⟨pairT 0 s,by simp [hs]⟩
      · exact ⟨pairT 1 s,by simp [hs]⟩
    · rintro ⟨s,hs⟩
      dsimp only at hs
      split at hs
      · exact Or.inl ⟨_,hs⟩
      · exact Or.inr ⟨_,hs⟩

theorem sideLE (ha : CE A) (hb : CE B) (hd : Disjoint A B) (he : C = A ∪ B) :
    turingLE A C := by
  have hc := ((RelativeEnumeration.decisions.2.2 C C).mp (turingLE.refl C)).2
  have eq : Aᶜ = Cᶜ ∪ B := by
    rw [he]
    ext x
    have h : x ∈ A → x ∉ B := fun hx => Set.disjoint_left.mp hd hx
    simp only [Set.mem_compl_iff,Set.mem_union]
    tauto
  apply (RelativeEnumeration.decisions.2.2 A C).mpr
  exact ⟨relativeCE ha C,eq.symm ▸ enumUnion hc (relativeCE hb C)⟩

theorem unionLE (ha : turingLE A X) (hb : turingLE B X) : turingLE (A ∪ B) X := by
  obtain ⟨e,he⟩ := ha
  obtain ⟨d,hd⟩ := hb
  have read := fun i : ℕ => (Generated.pr _ (pairT_pr.comp (.const i) Primrec.id)).bind
    generatedInterpreter
  have test := Primrec.ite (Primrec.eq.comp fstT_pr (.const 0)) sndT_pr (.const 1)
  obtain ⟨u,hu⟩ := (((read e).pair (read d)).bind (.pr _ test)).uniform
  refine ⟨u,fun x => ?_⟩
  simp only [hu,id_eq,Part.bind_some,Machine.left,Machine.right,Part.eq_some_iff.mpr (he x),
    Part.eq_some_iff.mpr (hd x)]
  by_cases h : x ∈ A <;> by_cases j : x ∈ B <;> simp [characteristic,bit,h,j]

theorem haltingCE : CE Oracle.K := by
  apply (C02_01.presentations _).1.mpr
  exact ⟨fun x => phi x ∅ x,emptyEval.comp .id .id,fun _ => Iff.rfl⟩

theorem haltingUndecidable : ¬ DecidableSet Oracle.K := by
  rintro ⟨f,hf,h⟩
  obtain ⟨e,he⟩ := indexOf hf
  obtain ⟨k,_,hk⟩ := OraclePrograms.ordinary
  apply C03_02.jumpNotBelow ∅
  refine ⟨k e,fun x => ?_⟩
  change characteristic Oracle.K x ∈ eval (k e) (full ∅) x
  rw [(hk e).2,he]
  by_cases hx : x ∈ Oracle.K
  · simp [characteristic,bit,hx,(h x).1 hx]
  · simp [characteristic,bit,hx,(h x).2 hx]

theorem splitAvoiding (hc : CE C) (hb : CE B) (hn : ¬ DecidableSet B) :
    ∃ A D, Split C B A D := by
  obtain ⟨c,b,_,rfl,_,_,_,_,hp,hd,hu,_⟩ := SplitStages.construction C B hc hb
  obtain ⟨_,ha,hf⟩ := SplitInjury.finiteInjury c b hn
  have lo (i) := lowOfFlag (A := SplitStages.piece c b i) (hf i).1 (hf i).2
  have l := sideLE (hp false).2 (hp true).2 hd hu
  have r := sideLE (hp true).2 (hp false).2 hd.symm (hu.trans (Set.union_comm _ _))
  refine ⟨_,_,(hp false).2,(hp true).2,hd,hu,lo false,lo true,ha false,ha true,l,r,
    joinLE l r,?_⟩
  rw [hu]
  exact unionLE (leJoinLeft _ _) (leJoinRight _ _)

theorem strictSplit (hc : CE C) (hn : ¬ DecidableSet C) :
    ∃ A D, Split C C A D ∧ Intermediate A C ∧ Intermediate D C := by
  obtain ⟨A,D,hs⟩ := splitAvoiding hc hc hn
  refine ⟨A,D,hs,?_⟩
  obtain ⟨_,_,_,_,_,_,na,nd,l,r,_,back⟩ := hs
  exact ⟨⟨bottomLE _,fun h => nd (back.trans
      (joinLE (h.trans (bottomLE D)) (turingLE.refl D))),l,na⟩,
    ⟨bottomLE _,fun h => na (back.trans
      (joinLE (turingLE.refl A) (h.trans (bottomLE A)))),r,nd⟩⟩

theorem sacksSplitting : Expected := by
  refine ⟨fun _ _ => splitAvoiding,fun _ => strictSplit,?_⟩
  obtain ⟨A,D,_,_,_,_,la,ld,_,_,_,_,f,g⟩ :=
    splitAvoiding haltingCE haltingCE haltingUndecidable
  exact ⟨A,D,la,ld,⟨f,g⟩,⟨jumpMono f,jumpMono g⟩,
    fun low => C03_02.jumpNotBelow Oracle.K ((jumpMono g).trans low.1)⟩

end
end PC2D1.FND05.D01_05
