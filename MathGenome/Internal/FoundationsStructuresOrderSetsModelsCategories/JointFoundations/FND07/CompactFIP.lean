import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND07.CompactFIP
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND07.SetTopology
import Batteries.Tactic.OpenPrivate

open FirstOrder FirstOrder.Language
open JointFoundations.FND02 JointFoundations.FND02.Core JointFoundations.FND02.Core.Omega
open private extSet memReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private cut from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
open private evalReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND07.SetTopology

universe w
namespace JointFoundations.FND07
open Topology.Syntax
variable {M : Type w} [Nonempty M] {E : M → M → Prop} {X A B C D : M}

private theorem compExists (H : modelsZF E) (X A : M) :
    ∃! B, complement E X A B := by
  obtain ⟨B,h⟩ := cut H X (fun x => ¬ E x A)
    (Core.mem none (some (0 : Fin 1))).not (fun _ => A)
    (by let _ := Core.interpret E; intro x; simp only [Core.satisfies, Formula.realize_not, memReal, Option.elim])
  exact ⟨B,h,fun _ k => extSet H fun x => (k x).trans (h x).symm⟩

omit [Nonempty M] in
private theorem flipComp (ha : incl E A X) (h : complement E X A B) :
    complement E X B A := by
  intro x
  exact ⟨fun hx => ⟨ha x hx, fun hb => ((h x).mp hb).2 hx⟩,
    fun ⟨hx,hn⟩ => Classical.byContradiction fun k => hn ((h x).mpr ⟨hx,k⟩)⟩

private def dualFamily (E : M → M → Prop) (X C D : M) :=
  ∀ B, E B D ↔ ∃ A, E A C ∧ complement E X A B

private theorem dualExists (H : modelsZF E) (X C : M) :
    ∃ D, dualFamily E X C D := by
  let p := complementF (some (some (0 : Fin 1))) (some none) none
  let v : Fin 1 → M := fun _ => X
  have hs (a b : M) : instanceRel E p v a b ↔ complement E X a b :=
    complementSemantics E (fun i : Option (Option (Fin 1)) => i.elim b (fun j => j.elim a v))
      (some (some (0 : Fin 1))) (some none) none
  obtain ⟨D,h,_⟩ := exactImage E H p v C (by
    intro a _
    simp only [hs]
    exact compExists H X a)
  simp only [hs] at h
  exact ⟨D,h⟩

-- Compose the internal enumeration with relative complementation by Replacement.
private theorem dualFinite (H : modelsZF E) (h : dualFamily E X C D)
    (hc : isFinite E C) : isFinite E D := by
  obtain ⟨o,ho,n,hn,f,hf,hr⟩ := hc
  let p : Form (Option (Option (Fin 2))) :=
    Core.exist (Core.eval (some (some (some 0))) (some (some none)) none ⊓
      complementF (some (some (some 1))) none (some none))
  let v : Fin 2 → M := fun i => if i = 0 then f else X
  have hs (i b : M) : instanceRel E p v i b ↔
      ∃ a, graphValue E f i a ∧ complement E X a b := by
    let _ := Core.interpret E
    simp only [instanceRel, Core.satisfies, p, existClause, Formula.realize_inf,
      evalReal, complementSemantics, Option.elim]
    rfl
  obtain ⟨g,⟨hg,he⟩,_⟩ := exactGraph E H p v n (by
    intro i hi
    simp only [hs]
    obtain ⟨a,ha,ua⟩ := hf.1.2 i hi
    obtain ⟨b,hb,ub⟩ := compExists H X a
    refine ⟨b,⟨a,ha,hb⟩,?_⟩
    rintro c ⟨d,hd,k⟩
    rw [ua d hd] at k
    exact ub c k)
  simp only [hs] at he
  refine ⟨o,ho,n,hn,g,hg,?_⟩
  intro b
  rw [h b]
  constructor
  · rintro ⟨a,ha,k⟩
    obtain ⟨i,hi⟩ := (hr a).mp ha
    exact ⟨i,(he i b).mpr ⟨(hf.1.1 i).mpr ⟨a,hi⟩,a,hi,k⟩⟩
  · rintro ⟨i,hi⟩
    obtain ⟨_,a,ha,k⟩ := (he i b).mp hi
    exact ⟨a,(hr a).mpr ⟨i,ha⟩,k⟩

private theorem dualSub (H : modelsZF E) {S P : M} (hc : familyOn E X C)
    (h : dualFamily E X C D) (hs : incl E S D) (hp : dualFamily E X S P) :
    incl E P C := by
  intro b hb
  obtain ⟨a,ha,k⟩ := (hp b).mp hb
  obtain ⟨c,hu,l⟩ := (h a).mp (hs a ha)
  rwa [(compExists H X a).unique k (flipComp (hc c hu) l)]

private theorem dualCover (H : modelsZF E) (h : dualFamily E X C D) :
    covers E X D ↔ ¬ ∃ x, commonPoint E X C x := by
  constructor
  · rintro hc ⟨x,hx,k⟩
    obtain ⟨b,hb,l⟩ := hc x hx
    obtain ⟨a,ha,t⟩ := (h b).mp hb
    exact ((t x).mp l).2 (k a ha)
  · intro hn x hx
    by_contra he
    apply hn
    refine ⟨x,hx,?_⟩
    intro a ha
    by_contra hu
    obtain ⟨b,hb,_⟩ := compExists H X a
    exact he ⟨b,(h b).mpr ⟨a,ha,hb⟩,(hb x).mpr ⟨hx,hu⟩⟩

theorem compact_iff_closed_fip {M : Type w} [Nonempty M] (E : M → M → Prop)
    (H : modelsZF E) (X T : M) (ht : isTopology E X T) :
    isCompact E X T ↔ ∀ C, (∀ A, E A C → isClosed E X T A) →
      finiteIntersectionProperty E X C → ∃ x, commonPoint E X C x := by
  constructor
  · intro hk C hc hf
    by_contra hn
    obtain ⟨D,hd⟩ := dualExists H X C
    have sub : incl E D T := by
      intro b hb
      obtain ⟨a,ha,k⟩ := (hd b).mp hb
      obtain ⟨u,hu,l⟩ := (hc a ha).2
      rwa [(compExists H X a).unique k l]
    obtain ⟨S,hs,fs,cs⟩ := hk.2 D sub ((dualCover H hd).mpr hn)
    obtain ⟨P,hp⟩ := dualExists H X S
    obtain ⟨x,hx,k⟩ := hf.2 P (dualSub H hf.1 hd hs hp) (dualFinite H hp fs)
    obtain ⟨a,ha,l⟩ := cs x hx
    obtain ⟨b,hb,_⟩ := compExists H X a
    exact ((hb x).mp (k b ((hp b).mpr ⟨a,ha,hb⟩))).2 l
  · intro hk
    refine ⟨ht,?_⟩
    intro C hc cov
    by_contra hn
    obtain ⟨D,hd⟩ := dualExists H X C
    have fam : familyOn E X C := fun a ha => ht.1 a (hc a ha)
    have closed : ∀ b, E b D → isClosed E X T b := by
      intro b hb
      obtain ⟨a,ha,k⟩ := (hd b).mp hb
      exact ⟨fun x hx => ((k x).mp hx).1,a,hc a ha,flipComp (fam a ha) k⟩
    have fip : finiteIntersectionProperty E X D := by
      refine ⟨fun b hb => (closed b hb).1,?_⟩
      intro S hs fs
      by_contra k
      obtain ⟨P,hp⟩ := dualExists H X S
      exact hn ⟨P,dualSub H fam hd hs hp,dualFinite H hp fs,(dualCover H hp).mpr k⟩
    obtain ⟨x,hx,k⟩ := hk D closed fip
    obtain ⟨a,ha,l⟩ := cov x hx
    obtain ⟨b,hb,_⟩ := compExists H X a
    exact ((hb x).mp (k b ((hd b).mpr ⟨a,ha,hb⟩))).2 l

omit [Nonempty M] in
private theorem preimageComplement {Y f V W U Z : M} (hf : graphOn E f X)
    (hy : ∀ x y, graphValue E f x y → E y Y)
    (hw : complement E Y V W) (hu : preimage E X f V U)
    (hz : complement E X U Z) : preimage E X f W Z := by
  intro x
  rw [hz x]
  constructor
  · rintro ⟨hx,hn⟩
    obtain ⟨y,he,_⟩ := hf.1.2 x hx
    exact ⟨hx,y,(hw y).mpr ⟨hy x y he,fun hv =>
      hn ((hu x).mpr ⟨hx,y,hv,he⟩)⟩,he⟩
  · rintro ⟨hx,y,hwy,he⟩
    refine ⟨hx,?_⟩
    intro h
    obtain ⟨_,z,hvz,hz'⟩ := (hu x).mp h
    have e := (hf.1.2 x hx).unique hz' he
    exact ((hw y).mp hwy).2 (e ▸ hvz)

theorem continuous_iff_closed_preimages {M : Type w} [Nonempty M] (E : M → M → Prop)
    (H : modelsZF E) (X T Y R f : M) (ht : isTopology E X T) (hr : isTopology E Y R)
    (hf : graphOn E f X) (hy : ∀ x y, graphValue E f x y → E y Y) :
    isContinuous E X T Y R f ↔ ∀ V, isClosed E Y R V →
      ∃ U, isClosed E X T U ∧ preimage E X f V U := by
  constructor
  · rintro hc V ⟨hv,W,hw,k⟩
    obtain ⟨U,hu,l⟩ := hc.2.2.2.2 W hw
    obtain ⟨Z,hz,_⟩ := compExists H X U
    exact ⟨Z,⟨fun x hx => ((hz x).mp hx).1,U,hu,flipComp (ht.1 U hu) hz⟩,
      preimageComplement hf hy (flipComp hv k) l hz⟩
  · intro hc
    refine ⟨ht,hr,hf,hy,?_⟩
    intro V hv
    obtain ⟨W,hw,_⟩ := compExists H Y V
    have k := flipComp (hr.1 V hv) hw
    obtain ⟨U,⟨_,Z,hz,l⟩,p⟩ := hc W ⟨fun y h => ((hw y).mp h).1,V,hv,k⟩
    exact ⟨Z,hz,preimageComplement hf hy k p l⟩

end JointFoundations.FND07
