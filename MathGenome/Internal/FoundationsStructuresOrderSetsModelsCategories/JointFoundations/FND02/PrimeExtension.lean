import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.PrimeExtension
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND07.Ultrafilter
import Batteries.Tactic.OpenPrivate

universe w
open JointFoundations.FND02.Core JointFoundations.FND07.Core
namespace JointFoundations.BooleanProof
open private satEx satAnd satEval satMem from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND07.C04_01
open private satNot from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND07.Ultrafilter

variable {M : Type w} [Nonempty M] {E : M → M → Prop}
variable {B z o m j n F : M}

omit [Nonempty M] in
private theorem closedOp {x y t : M} (g : boolBinaryOp E B m)
    (hx : E x B) (hy : E y B) (h : boolBinaryValue E m x y t) : E t B := by
  obtain ⟨D,d,_,c⟩ := g
  obtain ⟨p,hp,v⟩ := h
  exact c p t ((d p).mpr ⟨x,hx,y,hy,hp⟩) v

private theorem relativeComplement (H : modelsZF E) (B I : M) :
    ∃ U, ∀ x, E x U ↔ E x B ∧ ¬ E x I := by
  have h := (FND02.exactSubset E H (n := 1) (mem none (some 0)).not ![I] B).exists
  simp only [satNot,satMem,Option.elim] at h
  exact h

private theorem inverseSubset (H : modelsZF E) {p : M} (g : graphOn E p B) (V : M) :
    ∃ U, boolSubset E U B ∧ ∀ x y, graphValue E p x y → (E x U ↔ E y V) := by
  obtain ⟨U,h⟩ := (FND02.exactSubset E H (n := 2)
    (exist (eval (some (some 0)) (some none) none ⊓ mem none (some (some 1))))
    ![p,V] B).exists
  simp only [satEx,satAnd,satEval,satMem,Option.elim] at h
  refine ⟨U,fun x hx => ((h x).mp hx).1,?_⟩
  intro x y v
  have hx := (g.1.1 x).mpr ⟨y,v⟩
  refine ⟨fun u => ?_,fun a => (h x).mpr ⟨hx,y,v,a⟩⟩
  obtain ⟨t,ht,a⟩ := ((h x).mp u).2
  exact (g.1.2 x hx).unique ht v ▸ a

theorem _root_.JointFoundations.FND02.primeUltraComplements :
    Specs.JointFoundations.FND02.primeUltraComplements_type.{w} := by
  intro M _ E H B z o m j n A
  obtain ⟨hz,ho,hm,hj,_⟩ := A.1.1
  constructor
  · intro I P
    obtain ⟨U,u⟩ := relativeComplement H B I
    have sub : boolSubset E U B := fun x h => ((u x).mp h).1
    have excludes := fun x h => ((u x).mp h).2
    have pr : properBoolFilter E B z o m U := by
      refine ⟨⟨sub,(u o).mpr ⟨ho,P.1.2⟩,?_,?_⟩,fun h => excludes z h P.1.1.2.1⟩
      · intro x y hx hy le
        exact (u y).mpr ⟨hy,fun a => excludes x hx (P.1.1.2.2.1 x y (sub x hx) a le)⟩
      · intro x y t hx hy v
        refine (u t).mpr ⟨closedOp hm (sub x hx) (sub y hy) v,fun a => ?_⟩
        exact (P.2 x y t (sub x hx) (sub y hy) v a).elim (excludes x hx) (excludes y hy)
    refine ⟨U,(FND07.ultrafilterTests E H B z o m j n A U pr).1.mpr ⟨pr,?_⟩,u⟩
    intro x y t hx hy v ht
    by_cases a : E x I
    · exact .inr ((u y).mpr ⟨hy,fun b => excludes t ht (P.1.1.2.2.2 x y t a b v)⟩)
    exact .inl ((u x).mpr ⟨hx,a⟩)
  · intro U W
    obtain ⟨I,u⟩ := relativeComplement H B U
    have sub : boolSubset E I B := fun x h => ((u x).mp h).1
    have excludes := fun x h => ((u x).mp h).2
    have P := (FND07.ultrafilterTests E H B z o m j n A U W.1).1.mp W
    refine ⟨I,⟨⟨⟨sub,(u z).mpr ⟨hz,W.1.2⟩,?_,?_⟩,fun h => excludes o h W.1.1.2.1⟩,?_⟩,u⟩
    · intro x y hx hy le
      exact (u x).mpr ⟨hx,fun a => excludes y hy (W.1.1.2.2.1 x y a (sub y hy) le)⟩
    · intro x y t hx hy v
      refine (u t).mpr ⟨closedOp hj (sub x hx) (sub y hy) v,fun a => ?_⟩
      exact (P.2 x y t (sub x hx) (sub y hy) v a).elim (excludes x hx) (excludes y hy)
    · intro x y t hx hy v ht
      by_cases a : E x U
      · exact .inr ((u y).mpr ⟨hy,fun b => excludes t ht (W.1.1.2.2.2 x y t a b v)⟩)
      exact .inl ((u x).mpr ⟨hx,a⟩)

private theorem dualIdeal (H : modelsZF E) (A : isBooleanAlgebra E B z o m j n)
    (P : properBoolFilter E B z o m F) :
    ∃ I, properBoolIdeal E B z o m j I ∧ ∀ x y, E x F → graphValue E n x y → E y I := by
  obtain ⟨I,sub,r⟩ := inverseSubset H A.2.1 F
  obtain ⟨hzo,hoz,c⟩ := FND07.complementLaws E H B z o m j n A
  have neg := A.2.1.1.2
  refine ⟨I,⟨⟨sub,(r z o hzo).mpr P.1.2.1,?_,?_⟩,
    fun h => P.2 ((r o z hoz).mp h)⟩,?_⟩
  · intro x y hx hy le
    obtain ⟨a,ha,_⟩ := neg x hx
    obtain ⟨b,hb,_⟩ := neg y (sub y hy)
    have rev := (c x a hx ha).2.2 y b (sub y hy) hb
    exact (r x a ha).mpr (P.1.2.2.1 b a ((r y b hb).mp hy)
      (A.2.2 x a hx ha).1 (rev.1.mp le))
  · intro x y t hx hy v
    obtain ⟨a,ha,_⟩ := neg x (sub x hx)
    obtain ⟨b,hb,_⟩ := neg y (sub y hy)
    obtain ⟨d,hd,_⟩ := neg t (closedOp A.1.1.2.2.2.1 (sub x hx) (sub y hy) v)
    have dm := (c x a (sub x hx) ha).2.2 y b (sub y hy) hb
    exact (r t d hd).mpr (P.1.2.2.2 a b d ((r x a ha).mp hx)
      ((r y b hb).mp hy) (dm.2.2.2 t d v hd))
  · intro x y hx v
    exact (r y x (c x y (P.1.1 x hx) v).2.1).mpr hx

private theorem pullUltra (H : modelsZF E) (A : isBooleanAlgebra E B z o m j n)
    {Q Z O i s c p V : M} (D : isBooleanAlgebra E Q Z O i s c)
    (f : booleanMap E B z o m j n Q Z O i s c p) (W : boolUltrafilter E Q Z O i V) :
    ∃ U, boolUltrafilter E B z o m U ∧ ∀ x y, graphValue E p x y → (E x U ↔ E y V) := by
  obtain ⟨⟨g,rng,pz,po,pm,_⟩,pn⟩ := f
  obtain ⟨U,sub,r⟩ := inverseSubset H g V
  have pr : properBoolFilter E B z o m U := by
    refine ⟨⟨sub,(r o O po).mpr W.1.1.2.1,?_,?_⟩,fun h => W.1.2 ((r z Z pz).mp h)⟩
    · intro x y hx hy le
      obtain ⟨a,ha,_⟩ := g.1.2 x (sub x hx)
      obtain ⟨b,hb,_⟩ := g.1.2 y hy
      exact (r y b hb).mpr (W.1.1.2.2.1 a b ((r x a ha).mp hx) (rng y b hy hb)
        (pm x y x a b a (sub x hx) hy le ha hb ha))
    · intro x y t hx hy v
      obtain ⟨a,ha,_⟩ := g.1.2 x (sub x hx)
      obtain ⟨b,hb,_⟩ := g.1.2 y (sub y hy)
      obtain ⟨d,hd,_⟩ := g.1.2 t (closedOp A.1.1.2.2.1 (sub x hx) (sub y hy) v)
      exact (r t d hd).mpr (W.1.1.2.2.2 a b d ((r x a ha).mp hx) ((r y b hb).mp hy)
        (pm x y t a b d (sub x hx) (sub y hy) v ha hb hd))
  refine ⟨U,(FND07.ultrafilterTests E H B z o m j n A U pr).2.1.mpr ?_,r⟩
  intro x y hx v
  obtain ⟨a,ha,_⟩ := g.1.2 x hx
  obtain ⟨b,hb,_⟩ := g.1.2 y (A.2.2 x y hx v).1
  rw [r x a ha,r y b hb]
  exact (FND07.ultrafilterTests E H Q Z O i s c D V W.1).2.1.mp W a b
    (rng x a hx ha) (pn x y a b hx v ha hb)

theorem _root_.JointFoundations.FND02.bpiFilterExtension :
    Specs.JointFoundations.FND02.bpiFilterExtension_type.{w} := by
  intro M _ E H bpi B z o m j n A F P
  obtain ⟨I,hI,dual⟩ := dualIdeal H A P
  obtain ⟨_,_,_,_,_,_,Q,Z,O,i,s,c,p,D,f,_,_,_,_,kernel,nontriv⟩ :=
    FND07.idealQuotient E H B z o m j n A I hI.1
  obtain ⟨J,hJ⟩ := bpi Q Z O i s c D (nontriv hI.2)
  obtain ⟨V,W,_⟩ := (FND02.primeUltraComplements E H Q Z O i s c D).1 J hJ
  obtain ⟨U,T,r⟩ := pullUltra H A D f W
  refine ⟨U,T,?_⟩
  intro x hx
  have xb := P.1.1 x hx
  obtain ⟨y,v,_⟩ := A.2.1.1.2 x xb
  -- The complement maps to zero, so the ultrafilter must contain x.
  have outside : ¬ E y U := fun hy => W.1.2 ((r y Z ((kernel y).mpr (dual x y hx v))).mp hy)
  exact of_not_not fun h =>
    outside (((FND07.ultrafilterTests E H B z o m j n A U T.1).2.1.mp T x y xb v).mpr h)

end JointFoundations.BooleanProof
