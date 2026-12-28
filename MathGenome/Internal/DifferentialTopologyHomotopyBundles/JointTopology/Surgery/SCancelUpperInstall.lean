import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SCancelSignedModel
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SCancelUpperAttach
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SCancelUpperBody
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SCancelUpperInstall
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SCancelUpperAttach
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SCancelUpperEnds

/-! Second rounded attachment in the signed height model of TOP02-6-A1.
The geometric inclusion gives the old map of the realization. Its agreement
with the attachment marking is required only near the incoming face. -/

noncomputable section
namespace JointTopology.Cancellation
open HandleData SurgeryData FlowCollar CollarExit Set Filter Topology
universe u

namespace SignedModel
variable {d k q : ℕ} [NeZero k] [NeZero q] {A L M : Closed.{u} d}
    {C : Cobordism A L} {D : Cobordism A M} {a : Framing L k (q+1)}
    {N : Framing M (k+1) q} {S : Step C.outgoing D.outgoing a}
    {p : Prepared S.endMap N} (m : SignedModel S p)

lemma base_same : base m.D₁ m.h = base m.D₂ m.h := by
  ext x
  constructor
  · exact fun h => ⟨m.sub h.1,h.2⟩
  · exact fun h => ⟨(show x ∈ below m.D₁ m.h from m.below_eq.symm ▸
      (show x ∈ below m.D₂ m.h from ⟨h.1,h.2.le⟩)).1,h.2⟩

def lower₂ : Region m.S₀ (below m.D₂ m.h) C.W where
  put := m.R₁.lower.put
  inj := by rw [← m.below_eq]; exact m.R₁.lower.inj
  cont := by rw [← m.below_eq]; exact m.R₁.lower.cont
  test := by rw [← m.below_eq]; exact m.R₁.lower.test

def ground₂ : Ground m.S₀ m.D₂ m.h L where
  i := m.R₁.ground.i
  inj := m.R₁.ground.inj
  image := m.R₁.ground.image.trans m.base_same
  push := m.R₁.ground.push
  lift := by rw [← m.base_same]; exact m.R₁.ground.lift

lemma old_avoids (x : C.W.X) (hx : x ∉ m.R₁.lower.put '' base m.D₁ m.h) :
    m.R₁.old x ∉ range D.outgoing.map := by
  intro he
  obtain ⟨z,⟨⟨hz,hn⟩,_⟩,eq⟩ := m.outgoing.symm.subset he
  have hl := m.R₁.meet z hz ⟨x,eq.symm⟩
  exact hx ⟨z,⟨hz,le_antisymm hl hn⟩,m.R₁.inj ((m.R₁.same z ⟨hz,hl⟩).trans eq)⟩

variable {P : Closed.{u} d} {E : Cobordism A P}

variable {m}

def Inclusion.realize (I : Inclusion m E) : Realization m.S₀ m.D₂ m.h L C.W E.W where
  ground := m.ground₂
  lower := m.lower₂
  upper := I.upper
  lowerBoundary := by
    intro z hz
    exact m.R₁.lowerBoundary z (m.below_eq.symm.subset hz)
  upperBoundary := I.boundary_test
  old := I.j ∘ m.R₁.old
  inj := I.inj.comp m.R₁.inj
  same := by
    intro z hz
    have h := m.below_eq.symm.subset hz
    exact (congrArg I.j (m.R₁.same z h)).trans (I.agree z h.1)
  meet := by
    rintro z hz ⟨x,hx⟩
    have h := I.meet z hz ⟨_,hx⟩
    exact m.R₁.meet z h ⟨x,I.inj (hx.trans (I.agree z h).symm)⟩
  cover := by
    intro y
    rcases I.cover y with ⟨x,rfl⟩ | ⟨z,hz,rfl⟩
    · rcases m.R₁.cover x with ⟨a,rfl⟩ | ⟨z,hz,rfl⟩
      · exact Or.inl ⟨a,rfl⟩
      · exact Or.inr ⟨z,⟨m.sub hz.1,hz.2⟩,(I.agree z hz.1).symm⟩
    · exact Or.inr ⟨z,⟨hz.1,le_of_not_gt fun h =>
        hz.2 (m.below_eq.symm.subset (show z ∈ below m.D₂ m.h from ⟨hz.1,h.le⟩)).1⟩,rfl⟩
  unchanged := by
    intro X f x hx
    have h : f x ∉ m.R₁.lower.put '' base m.D₁ m.h := by rw [m.base_same]; exact hx
    exact (m.R₁.unchanged X f x h).trans (I.test X _ x (m.old_avoids _ h))

lemma Inclusion.incoming (I : Inclusion m E) (T : Step D.outgoing E.outgoing N)
    (hS : S.glue.old ∘ C.incoming.map = D.incoming.map)
    (hj : ∀ x, I.j =ᶠ[𝓝 (D.incoming.map x)] T.glue.old) (x : A.X) :
    I.realize.old =ᶠ[𝓝 (C.incoming.map x)] T.glue.old ∘ S.glue.old := by
  have h := hj x
  rw [← hS,Function.comp_apply] at h
  exact ((m.incoming x).fun_comp I.j).trans (h.comp_tendsto S.glue.oldEmb.continuous.continuousAt)

private lemma outgoing_iff {A B : Closed.{u} d} (F : Cobordism A B) (y : F.W.X) :
    y ∈ range F.outgoing.map ↔ y ∈ boundary F.W.smooth ∧ y ∉ range F.incoming.map := by
  constructor
  · rintro ⟨b,rfl⟩
    refine ⟨(F.outgoing.incl b).property,?_⟩
    rintro ⟨a,ha⟩
    exact disjoint_left.mp F.separate (mem_range_self a) ⟨b,Subtype.ext ha.symm⟩
  · rintro ⟨hy,hn⟩
    have h : (⟨y,hy⟩ : boundary F.W.smooth) ∈ range F.incoming.incl ∪ range F.outgoing.incl :=
      F.cover.symm.subset (mem_univ _)
    rcases h with ⟨a,ha⟩ | ⟨b,hb⟩
    · exact (hn ⟨a,congrArg Subtype.val ha⟩).elim
    · exact ⟨b,congrArg Subtype.val hb⟩

lemma Inclusion.outgoing (I : Inclusion m E)
    (hi : I.j ∘ D.incoming.map = E.incoming.map)
    (hb : ∀ x, x ∉ range D.outgoing.map → I.j x ∈ boundary E.W.smooth →
      x ∈ boundary D.W.smooth) :
    I.upper.put '' (added m.D₂ m.h ∩ frontier m.D₂) = range E.outgoing.map := by
  ext y
  rw [outgoing_iff E y]
  constructor
  · rintro ⟨z,⟨⟨hz,hh⟩,hf⟩,rfl⟩
    refine ⟨(I.boundary_test z hz).mpr hf,?_⟩
    rw [← hi]
    rintro ⟨a,ha⟩
    have h := I.meet z hz ⟨_,ha⟩
    have eq : m.R₁.upper.put z = D.incoming.map a :=
      I.inj ((I.agree z h).trans ha.symm)
    have hf' := (m.R₁.upperBoundary z h).mp (by rw [eq]; exact (D.incoming.incl a).property)
    have out := m.outgoing.subset ⟨z,⟨⟨h,hh⟩,hf'⟩,eq⟩
    exact ((outgoing_iff D _).mp out).2 (mem_range_self _)
  · rintro ⟨hy,hn⟩
    rw [← hi] at hn
    rcases I.cover y with ⟨x,rfl⟩ | ⟨z,⟨hz,ho⟩,rfl⟩
    · have hx : x ∈ range D.outgoing.map := by
        by_contra h
        apply h
        refine (outgoing_iff D x).mpr ⟨hb x h hy,?_⟩
        rintro ⟨a,rfl⟩
        exact hn ⟨a,rfl⟩
      obtain ⟨z,⟨⟨hz,hh⟩,_⟩,rfl⟩ := m.outgoing.symm.subset hx
      rw [I.agree z hz] at hy ⊢
      exact ⟨z,⟨⟨m.sub hz,hh⟩,(I.boundary_test z (m.sub hz)).mp hy⟩,rfl⟩
    · have hh : 0 ≤ m.h z := le_of_not_gt fun h =>
        ho (m.below_eq.symm.subset (show z ∈ below m.D₂ m.h from ⟨hz,h.le⟩)).1
      exact ⟨z,⟨⟨hz,hh⟩,(I.boundary_test z hz).mp hy⟩,rfl⟩

theorem Inclusion.marked (I : Inclusion m E) (T : Step D.outgoing E.outgoing N)
    (hS : S.glue.old ∘ C.incoming.map = D.incoming.map)
    (hT : T.glue.old ∘ D.incoming.map = E.incoming.map)
    (hj : ∀ x, I.j =ᶠ[𝓝 (D.incoming.map x)] T.glue.old)
    (hb : ∀ x, x ∉ range D.outgoing.map → I.j x ∈ boundary E.W.smooth →
      x ∈ boundary D.W.smooth) :
    ∃ R₂ : Realization m.S₀ m.D₂ m.h L C.W E.W,
      (∀ x, R₂.lower.put (R₂.ground.i x) = C.outgoing.map x) ∧
      R₂.upper.put '' (added m.D₂ m.h ∩ frontier m.D₂) = range E.outgoing.map ∧
      ∀ x, R₂.old =ᶠ[𝓝 (C.incoming.map x)] T.glue.old ∘ S.glue.old := by
  have hi : I.j ∘ D.incoming.map = E.incoming.map :=
    (show I.j ∘ D.incoming.map = T.glue.old ∘ D.incoming.map from
      funext fun x => (hj x).eq_of_nhds).trans hT
  exact ⟨I.realize,m.ground,I.outgoing hi hb,I.incoming T hS hj⟩

end SignedModel

/-- Complete the marked second step using the same enlarged body for the
rounded attachment and for the realization in signed coordinates. -/
theorem install_conditional
    (makeModel : signedModelType.{u})
    (enlarge : SignedModel.enlargeBodyType.{u})
    (attach : SignedModel.installAttachmentType.{u}) :
    installType.{u} := by
  intro d k q _ _ A L M C D a N c S hS p
  obtain ⟨m⟩ := makeModel c S hS p
  obtain ⟨P, E, ⟨I⟩⟩ := enlarge c S hS p m
  obtain ⟨B, hj⟩ := attach c S hS p m P E I
  obtain ⟨T, hglue⟩ := completeStep B
  rw [← hglue] at hj
  have hT : T.glue.old ∘ D.incoming.map = E.incoming.map := by
    rw [← I.incoming]
    exact funext fun x => (hj x).eq_of_nhds.symm
  exact ⟨m, P, E, T, hT, I.toInclusion.marked T hS hT hj I.reflect⟩

end JointTopology.Cancellation

section
universe manual_level0
theorem _root_.«JointTopology».«Cancellation».«install» : _root_.«JointTopology».«Cancellation».«installType».{manual_level0} :=
  @_root_.«JointTopology».«Cancellation».«install_conditional».{manual_level0} (@_root_.«JointTopology».«Cancellation».«signedModel».{manual_level0}) (@_root_.«JointTopology».«Cancellation».«SignedModel».«enlargeBody».{manual_level0}) (@_root_.«JointTopology».«Cancellation».«SignedModel».«installAttachment».{manual_level0})
end
