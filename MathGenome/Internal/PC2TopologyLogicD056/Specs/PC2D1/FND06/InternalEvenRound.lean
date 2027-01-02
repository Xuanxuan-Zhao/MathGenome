import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.InternalOddRound

open JointFoundations.FND02 JointFoundations.FND02.Core
namespace PC2D1.FND06.InternalEvenRound
open TypeRecords LiftData ResponseTree D01_09e1 Homogeneity InternalIteration InternalOddRound
universe u
variable {M : Type u} (W : World M) (P : Data M)

/-- The higher top is the image of a top witnessing the original pair.
The unextended vector y is shared by the two realizations. -/
def Switch (c o L J u κ r w τ : M) : Prop :=
  AtStage W P c o fun U _ H =>
    ∃ δ B C h i j t l m p y x b d K R D,
      δ.val = P.δ ∧ ImageAt W P c o L B.val ∧ ImageAt W P c o J C.val ∧
      K.val = κ ∧ R.val = r ∧ D.val = τ ∧
      Internal.Succ U B h ∧ Internal.Succ U h i ∧ Internal.Succ U i j ∧
      Internal.Succ U C t ∧ U.r j t ∧
      (Internal.pack U m K b).val = u ∧ (Internal.pack U m D d).val = w ∧
      initialSlots U l m p ∧ Internal.Match U l p y x ∧ Internal.Get U x l B ∧
      Internal.Realizes U H.val h δ m x K b ∧ flat U m K b l R ∧
      Internal.Realizes U H.val t δ l y K R ∧ Internal.Elastic U l R ∧
      aboveOmega U K D ∧ U.r D δ ∧ Inacc U D ∧
      Internal.Realizes U H.val j δ m x D d ∧ Internal.Elastic U m d ∧
      Internal.Exceeds U H δ l m p D d K R

def ReturnEdge (c n a o e q κ r w τ : M) : Prop :=
  ∃ b ρ f K y, (n = W.num 0 → b = o) ∧ (n ≠ W.num 0 → b = a) ∧
    Active W.r c o b κ ρ f ∧ inV W f P.δ ∧ Mark W.r c o b κ ∧
    aboveOmega W τ ρ ∧ W.r ρ P.δ ∧
    (∀ i z k σ h, W.r i o → Active W.r c i z k σ h → W.r σ ρ) ∧
    (∃ l, TypeRecords.Domain W l ∧ W.r κ l ∧
      InternalStages.AgreeBelow W.r (InternalIteration.Domain W.r P.ω c o)
        (InternalIteration.Domain W.r P.ω c b) l) ∧
    InternalStages.AgreeBelow W.r (InternalIteration.Domain W.r P.ω c o)
      (InternalIteration.Domain W.r P.ω c e) ρ ∧
    Map W.r P.ω c a e q q ∧
    (∀ i x v, W.r i n → graphValue W.r q i (W.pair x v) → Map W.r P.ω c a e v v) ∧
    Map W.r P.ω c a e κ K ∧ Map W.r P.ω c a e r y ∧
    AtStage W P c e fun U _ _ =>
      ∃ l m D d k z, D.val = τ ∧ k.val = K ∧ z.val = y ∧
        (Internal.pack U m D d).val = w ∧ Internal.Succ U l m ∧ bareLower U m D d l k z

def Append (n m s x v : M) : Prop :=
  cut W.r v n s ∧ graphOn W.r v m ∧ graphValue W.r v n x

def Completion (T L J R Γ n s a q G c o g u κ r c' e w : M) : Prop :=
  Next W.r o e ∧ InternalEvaluation.Same W.r c c' o ∧
  InternalEvaluation.Stable W.r P.ω c c' o ∧
  InternalIteration.Finite W.r P.ω c' e ∧ Bounds W P c' e ∧
  InternalEvaluation.Table W.r P.ω c' e ∧
  ∃ k v t τ m G', Position W P T s n k v t ∧
    Realization W P c o L k g w true ∧ Switch W P c o L J u κ r w τ ∧
    inV W w P.δ ∧ ReturnEdge W P c' n a o e q κ r w τ ∧ LegalReply W P c' e Γ q w ∧
    Next W.r n m ∧ Append W n m G g G' ∧
    ∀ x, W.r x P.X → ∃ s' q', Append W n m s x s' ∧ Append W n m q (W.pair x w) q' ∧
      Prefix W P T L R Γ m s' c' e q' G'

def Step (T L J R Γ x y : M) : Prop :=
  ∃ n s c a q G d o g u κ r c' e w,
    x = W.pair (key W n s c a q G) (output W d o g u κ r) ∧ y = W.pair c' (W.pair e w) ∧
    Prefix W P T L R Γ n s c a q G ∧ Extension W P T L Γ n s c a q G d o g u κ r ∧
    Completion W P T L J R Γ n s a q G d o g u κ r c' e w

def Selection [Nonempty M] (T L J R Γ : M) : Prop :=
  Reflection.Def₂ W.r (Step W P T L J R Γ) ∧
  ∃ D F, graphOn W.r F D ∧
    (∀ x, W.r x D ↔ ∃ y, Step W P T L J R Γ x y) ∧
    ∀ x y, graphValue W.r F x y → Step W P T L J R Γ x y

def Expected.extend : Prop :=
  ∀ {M : Type u} [Nonempty M] (W : World M) (P : Data M) (A : M)
    (H : {C // Hierarchy W C}) (T L L₁ R Γ : M), assumptions W P A →
    Defined W H → listing W P T → indiscernibles W P H L L₁ →
    construction W P H T L L₁ R Γ →
    ∃ β C J gap L₂ L₃ J₁, PreExtender.IsOrdinal W.r β ∧ W.r P.δ β ∧ TypeRecords.Domain W C ∧
      inV W P.S C ∧ W.r C β ∧ TypeRecords.Domain W L ∧ TypeRecords.Domain W J ∧
      W.r β L ∧ W.r L J ∧ TypeRecords.Domain W gap ∧ W.r L gap ∧ W.r gap J ∧
      Internal.Succ W L L₁ ∧ Internal.Succ W L₁ L₂ ∧ Internal.Succ W L₂ L₃ ∧
      Internal.Succ W J J₁ ∧ W.r L₃ J₁ ∧ D01_09c5.InternalTops W H P.δ β L J L₁ L₃ J₁ ∧
      (∀ n s c a q G d o g u κ r, Prefix W P T L R Γ n s c a q G →
        Extension W P T L Γ n s c a q G d o g u κ r →
        ∃ c' e w, Completion W P T L J R Γ n s a q G d o g u κ r c' e w) ∧
      Selection W P T L J R Γ

end PC2D1.FND06.InternalEvenRound
