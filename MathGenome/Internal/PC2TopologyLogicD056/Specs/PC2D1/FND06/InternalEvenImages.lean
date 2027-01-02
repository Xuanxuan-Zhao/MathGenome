import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.InternalEvenRound

open JointFoundations.FND02 JointFoundations.FND02.Core
namespace PC2D1.FND06.InternalEvenImages
open InternalEvenRound D01_09c5
open TypeRecords LiftData ResponseTree D01_09e1 Homogeneity InternalIteration InternalOddRound
universe u
variable {M : Type u} (W : World M) (P : Data M)

def ModelsAt (W : World M) (P : Data M) (c a : M) : Prop :=
  ∀ U : World (Carrier W P c a), [Nonempty (Carrier W P c a)] →
    (∀ x y, U.r x y ↔ W.r x.val y.val) → SetTheory.models U.r Core.ZFC

def DataAt (W : World M) (P : Data M) (c o L : M) : Prop :=
  ∀ (U : World (Carrier W P c o)) [Nonempty (Carrier W P c o)],
    (∀ x y, U.r x y ↔ W.r x.val y.val) →
    ∀ S B δ : Carrier W P c o, ImageAt W P c o P.S S.val →
      ImageAt W P c o L B.val → δ.val = P.δ →
      ∃ D A C, assumptions U D A ∧ D.S = S ∧ D.δ = δ ∧ D.ω.val = P.ω ∧
        U.r δ B ∧ inV U S C ∧ U.r C B

def TopsAt (W : World M) (P : Data M) (c o L J : M) : Prop :=
  ∀ (U : World (Carrier W P c o)) [Nonempty (Carrier W P c o)],
    (∀ x y, U.r x y ↔ W.r x.val y.val) →
    ∀ (H : {A // Hierarchy U A}), Defined U H →
    ∀ S B δ : Carrier W P c o, ImageAt W P c o P.S S.val →
      ImageAt W P c o L B.val → δ.val = P.δ →
      ∃ β C h i j t, ImageAt W P c o J C.val ∧
        InternalTops U H δ β B C h j t ∧ TypeRecords.Domain U B ∧ U.r δ B ∧
        Internal.Succ U B h ∧ Internal.Succ U h i ∧ Internal.Succ U i j ∧
        Internal.Succ U C t ∧ U.r j t ∧ inV U S β

def Recomputed (W : World M) (P : Data M) (C e Γ q K y w : M) : Prop :=
  ∀ (V : World (Carrier W P C e)) [Nonempty (Carrier W P C e)],
    (∀ x y, V.r x y ↔ W.r x.val y.val) →
    ∀ (H : {B // Hierarchy V B}), Defined V H →
    ∀ l m k z : Carrier W P C e, k.val = K → z.val = y → Internal.Succ V l m →
      (∃ τ d, (Internal.pack V m τ d).val = w) →
      ∃ D : Data (Carrier W P C e), ∃ J Q b, D.δ.val = P.δ ∧ D.θ.val = P.θ ∧
        ImageAt W P C e Γ J.val ∧ Q.val = q ∧
        graphValue V.r J Q (Internal.pack V m k b) ∧ flat V m k b l z

def Expected.images : Prop :=
  ∀ {M : Type u} [Nonempty M] (W : World M) (P : Data M) (A : M)
    (H : {C // Hierarchy W C}) (T L L₁ R Γ : M), assumptions W P A →
    Defined W H → listing W P T → indiscernibles W P H L L₁ →
    construction W P H T L L₁ R Γ →
    ∀ β C J gap L₂ L₃ J₁, (PreExtender.IsOrdinal W.r β ∧ W.r P.δ β ∧ TypeRecords.Domain W C ∧
      inV W P.S C ∧ W.r C β ∧ TypeRecords.Domain W L ∧ TypeRecords.Domain W J ∧
      W.r β L ∧ W.r L J ∧ TypeRecords.Domain W gap ∧ W.r L gap ∧ W.r gap J ∧
      Internal.Succ W L L₁ ∧ Internal.Succ W L₁ L₂ ∧ Internal.Succ W L₂ L₃ ∧
      Internal.Succ W J J₁ ∧ W.r L₃ J₁ ∧ D01_09c5.InternalTops W H P.δ β L J L₁ L₃ J₁) →
    (∀ c a, InternalIteration.Finite W.r P.ω c a → Bounds W P c a →
      ModelsAt W P c a ∧ DataAt W P c a L ∧ TopsAt W P c a L J ∧
      ∀ (U : World (Carrier W P c a)) [Nonempty (Carrier W P c a)],
        (∀ x y, U.r x y ↔ W.r x.val y.val) →
        ∀ (H' : {B // Hierarchy U B}), Defined U H' →
        ∀ J' : Carrier W P c a, ImageAt W P c a Γ J'.val →
        ∃ D A' T' L' L₁' R', assumptions U D A' ∧ construction U D H' T' L' L₁' R' J' ∧
          D.δ.val = P.δ ∧ D.θ.val = P.θ ∧ D.ω.val = P.ω ∧
          setIncl W.r P.X D.X.val ∧ ImageAt W P c a R R'.val) ∧
    ∀ n s c a q G c' o g u κ r w τ e C' K y,
      Prefix W P T L R Γ n s c a q G →
      Extension W P T L Γ n s c a q G c' o g u κ r →
      Switch W P c' o L J u κ r w τ →
      Next W.r o e → InternalEvaluation.Same W.r c' C' o →
      InternalIteration.Finite W.r P.ω C' e → Bounds W P C' e →
      Map W.r P.ω C' a e q q → Map W.r P.ω C' a e κ K → Map W.r P.ω C' a e r y →
      Recomputed W P C' e Γ q K y w

end PC2D1.FND06.InternalEvenImages
