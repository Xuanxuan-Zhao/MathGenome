import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.InternalFixation
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.InternalLiftTests
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.InternalOneStep

open JointFoundations.FND02 JointFoundations.FND02.Core
namespace PC2D1.FND06.InternalOddRound
open TypeRecords LiftData ResponseTree D01_09e1 Homogeneity InternalIteration
universe u
variable {M : Type u} (W : World M) (P : Data M)

/-- Internal recursion table for i ↦ 2i, including its endpoint. -/
def Twice (i a : M) : Prop :=
  ∃ d f, Next W.r i d ∧ graphOn W.r f d ∧ graphValue W.r f (W.num 0) (W.num 0) ∧
    graphValue W.r f i a ∧ ∀ j, W.r j i → ∃ j' x y z, Next W.r j j' ∧
      graphValue W.r f j x ∧ Next W.r x y ∧ Next W.r y z ∧ graphValue W.r f j' z

def Position (T s i k v t : M) : Prop :=
  graphValue W.r T i t ∧ Omega.finiteSeq W.r P.ω k t ∧ W.r k P.ω ∧
  Le W.r k i ∧ cut W.r s k v

def Previous (T t k i j h b : M) : Prop :=
  W.r j i ∧ Next W.r h k ∧ (∃ v, graphValue W.r T j v ∧ cut W.r t h v) ∧
  ∃ a, Twice W j a ∧ Next W.r a b

def Bounds (c a : M) : Prop :=
  ∀ i b k r g, W.r i a → Active W.r c i b k r g → W.r P.θ k ∧ W.r r P.δ

abbrev Carrier (c a : M) := {x // InternalIteration.Domain W.r P.ω c a x}

/-- Evaluate a predicate in the indicated collapsed stage. -/
def AtStage (c a : M)
    (F : ∀ U : World (Carrier W P c a), [Nonempty (Carrier W P c a)] →
      {B // Hierarchy U B} → Prop) : Prop :=
  ∃ (U : World (Carrier W P c a)) (_ne : Nonempty (Carrier W P c a)),
    (∀ x y, U.r x y ↔ W.r x.val y.val) ∧
    ∃ H : {B // Hierarchy U B}, Defined U H ∧ F U H

def ImageAt (c a x y : M) := Map W.r P.ω c (W.num 0) a x y

/-- The same labelled graph slots at either of the two heights. -/
def Realization (c a L k g w : M) (answer : Bool) : Prop :=
  AtStage W P c a fun U _ H =>
    ∃ S B δ K l m x η τ d, ImageAt W P c a P.S S.val ∧ ImageAt W P c a L B.val ∧
      δ.val = P.δ ∧ K.val = k ∧ (Internal.pack U m τ d).val = w ∧
      Internal.Succ U K l ∧ Internal.Succ U l m ∧
      (if answer then twoBelow U η B else Internal.Succ U B η) ∧
      Internal.Realizes U H.val η δ m x τ d ∧
      Internal.Get U x (U.num 0) S ∧ Internal.Get U x l B ∧
      ∀ i, U.r i K → ∃ j y, Internal.Succ U i j ∧ U.r j l ∧
        graphValue W.r g i.val y.val ∧ Internal.Get U x j (U.pair i y)

def Section (c a k v t g : M) : Prop :=
  InternalIteration.Domain W.r P.ω c a g ∧
  ∃ S γ q, ImageAt W P c a P.S S ∧ ImageAt W P c a P.γ γ ∧
    Omega.finiteSeq W.r γ k g ∧ sync W P k v t q ∧ node W.r S k q g

def Branch (T c G i a o k t g : M) : Prop :=
  (i = W.num 0 → Pad W.r c a ∧ g = W.num 0) ∧
  (i ≠ W.num 0 → ∃ j h b f y, Previous W T t k i j h b ∧ Parent W.r c a b ∧
    graphValue W.r G j f ∧ Map W.r P.ω c b o f y ∧ cut W.r g h y)

/-- The response is legal against the request recomputed in the new even model. -/
def LegalReply (c e Γ q w : M) : Prop :=
  AtStage W P c e fun U _ H =>
    ∃ D : Data (Carrier W P c e), ∃ J Q l m κ b r τ d, D.δ.val = P.δ ∧ D.θ.val = P.θ ∧
      ImageAt W P c e Γ J.val ∧ Q.val = q ∧ graphValue U.r J Q (Internal.pack U m κ b) ∧
      flat U m κ b l r ∧ (Internal.pack U m τ d).val = w ∧ response U D H l m κ r τ d

def InTree (c a R q : M) : Prop := ∃ Y, ImageAt W P c a R Y ∧ W.r q Y

def History (T L R Γ s c q G i : M) : Prop :=
  ∃ a o e k v t g x w m τ d p κ ρ f,
    Twice W i a ∧ Next W.r a o ∧ Next W.r o e ∧ Position W P T s i k v t ∧
    graphValue W.r G i g ∧ graphValue W.r s i x ∧ graphValue W.r q i (W.pair x w) ∧
    w = Internal.pack W m τ d ∧ cut W.r q i p ∧ InTree W P c a R p ∧
    Section W P c o k v t g ∧ Branch W P T c G i a o k t g ∧
    Realization W P c o L k g w true ∧
    (∃ b, Active W.r c o b κ ρ f ∧ (i = W.num 0 → b = o) ∧ (i ≠ W.num 0 → b = a)) ∧
    aboveOmega W τ ρ ∧ LegalReply W P c e Γ p w ∧
    ∀ j z, W.r j P.ω → Twice W j z → Node W.r P.ω c z → Le W.r e z → Map W.r P.ω c e z w w

/-- q stores all preceding q's by restriction and all w's as second coordinates.
G is the graph of the g's. The last stage is a = 2n. -/
def Prefix (T L R Γ n s c a q G : M) : Prop :=
  W.r n P.ω ∧ Omega.finiteSeq W.r P.X n s ∧ Twice W n a ∧
  InternalIteration.Finite W.r P.ω c a ∧ Bounds W P c a ∧
  graphOn W.r q n ∧ graphOn W.r G n ∧ InTree W P c a R q ∧
  ∀ i, W.r i n → History W P T L R Γ s c q G i

def Asked (c a Γ q k u κ r : M) : Prop :=
  AtStage W P c a fun U _ _ =>
    ∃ J Q K l m b d z, ImageAt W P c a Γ J.val ∧ Q.val = q ∧ K.val = k ∧
      Internal.Succ U K l ∧ Internal.Succ U l m ∧ d.val = κ ∧
      graphValue U.r J Q (Internal.pack U m d b) ∧ (Internal.pack U m d b).val = u ∧
      flat U m d b l z ∧ z.val = r ∧ Internal.Elastic U l z ∧
      Inacc U d ∧ W.r P.θ κ ∧ W.r κ P.δ

def Comparison (c a k u w p : M) : Prop :=
  AtStage W P c a fun U _ H =>
    ∃ δ K l m b d τ y f, δ.val = P.δ ∧ K.val = k ∧ f.val = p ∧
      Internal.Succ U K l ∧ Internal.Succ U l m ∧ insertBeforeLast U K l m f ∧
      (Internal.pack U m d b).val = u ∧ (Internal.pack U l τ y).val = w ∧
      Internal.Elastic U l y ∧ Internal.Exceeds U H δ l m f d b τ y

def Inserted (c o k u w p : M) : Prop :=
  AtStage W P c o fun U _ _ =>
    ∃ K l m b d τ y f, K.val = k ∧ f.val = p ∧ Internal.Succ U K l ∧
      Internal.Succ U l m ∧ insertBeforeLast U K l m f ∧
      (Internal.pack U m d b).val = u ∧ (Internal.pack U l τ y).val = w ∧
      Internal.Lower U l m f d b τ y

def NewEdge (T n q c a o t k g u κ : M) : Prop :=
  ∃ j h b x w m τ d p ρ f y z,
    Previous W T t k n j h b ∧ graphValue W.r q j (W.pair x w) ∧
    w = Internal.pack W m τ d ∧ Comparison W P c a k u w p ∧
    Active W.r c a b τ ρ f ∧ inV W f P.δ ∧ aboveOmega W κ ρ ∧ Mark W.r c a b τ ∧
    (∃ l, TypeRecords.Domain W l ∧ W.r τ l ∧
      InternalStages.AgreeBelow W.r (InternalIteration.Domain W.r P.ω c a)
        (InternalIteration.Domain W.r P.ω c b) l) ∧
    InternalStages.AgreeBelow W.r (InternalIteration.Domain W.r P.ω c a)
      (InternalIteration.Domain W.r P.ω c o) ρ ∧
    Map W.r P.ω c b o w y ∧ Inserted W P c o k u y p ∧ graphValue W.r g h z

def Extension (T L Γ n s c a q G c' o g u κ r : M) : Prop :=
  Next W.r a o ∧ InternalEvaluation.Same W.r c c' a ∧
  InternalEvaluation.Stable W.r P.ω c c' a ∧
  InternalIteration.Finite W.r P.ω c' o ∧ Bounds W P c' o ∧
  InternalEvaluation.Table W.r P.ω c' o ∧
  ∃ k v t, Position W P T s n k v t ∧ Asked W P c a Γ q k u κ r ∧
    Section W P c' o k v t g ∧ Branch W P T c' G n a o k t g ∧
    Realization W P c' o L k g u false ∧
    (n = W.num 0 → ∀ x, Map W.r P.ω c' a o x x) ∧
    (n ≠ W.num 0 → NewEdge W P T n q c' a o t k g u κ)

def key (n s c a q G : M) := W.pair n (W.pair s (W.pair c (W.pair a (W.pair q G))))
def output (c o g u κ r : M) := W.pair c (W.pair o (W.pair g (W.pair u (W.pair κ r))))

def Step (T L R Γ x y : M) : Prop :=
  ∃ n s c a q G c' o g u κ r, key W n s c a q G = x ∧ output W c' o g u κ r = y ∧
    Prefix W P T L R Γ n s c a q G ∧ Extension W P T L Γ n s c a q G c' o g u κ r

/-- A single ordinal enumeration covering the chosen outputs, with first
successful index used for each input. Both tables are sets in V. -/
def Selection [Nonempty M] (T L R Γ : M) : Prop :=
  Reflection.Def₂ W.r (Step W P T L R Γ) ∧
  ∃ α F D J, isOrdSet W.r α ∧ graphOn W.r F α ∧ graphOn W.r J D ∧
    (∀ x, W.r x D ↔ ∃ y, Step W P T L R Γ x y) ∧
    ∀ x y, graphValue W.r J x y → Step W P T L R Γ x y ∧
      ∃ i, graphValue W.r F i y ∧ ∀ j z, W.r j i → graphValue W.r F j z →
        ¬ Step W P T L R Γ x z

namespace Expected
def PrefixType := ∀ {M : Type u}, World M → Data M →
  M → M → M → M → M → M → M → M → M → M → Prop
def PrefixValue := @InternalOddRound.Prefix.{u}

def extend : Prop :=
  ∀ {M : Type u} [Nonempty M] (W : World M) (P : Data M) (A : M)
    (H : {C // Hierarchy W C}) (T L L₁ R Γ : M), assumptions W P A →
    Defined W H → listing W P T → indiscernibles W P H L L₁ →
    construction W P H T L L₁ R Γ →
    (let z := W.num 0
     Prefix W P T L R Γ z z z z z z) ∧
    (∀ n s c a q G, Prefix W P T L R Γ n s c a q G →
      ∃ c' o g u κ r, Extension W P T L Γ n s c a q G c' o g u κ r) ∧
    Selection W P T L R Γ
end Expected
end PC2D1.FND06.InternalOddRound
