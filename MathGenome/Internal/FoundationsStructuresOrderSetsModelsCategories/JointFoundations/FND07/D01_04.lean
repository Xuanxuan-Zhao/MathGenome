import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND07.RoundedIdeals
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND07.C06_02

namespace JointFoundations.FND07
universe u v

private theorem roundedImageSup {A : Type u} [PartialOrder A] {B : Set A}
    (hA : IsDcpo A) {E : Type v} [PartialOrder E] (hE : IsDcpo E)
    (f : B → E) (hf : Monotone f) :
    ∃ H : RoundedIdeal B → E,
      (∀ I, IsJoin (f '' {a : B | a.val ∈ I.val}) (H I)) ∧
      @Continuous _ _ (Topology.scott (RoundedIdeal B) Set.univ)
        (Topology.scott E Set.univ) H := by
  have hd (I : RoundedIdeal B) : Dir {a : B | a.val ∈ I.val} := by
    have d := roundedIdeal_dir hA I
    obtain ⟨a, ha⟩ := d.1
    refine ⟨⟨⟨a, I.property.1 ha⟩, ha⟩, ?_⟩
    intro b hb c hc
    obtain ⟨x, hx, hbx, hcx⟩ := d.2 b.val hb c.val hc
    exact ⟨⟨x, I.property.1 hx⟩, hx, hbx, hcx⟩
  have ex (I : RoundedIdeal B) := hE _ (dir_image_of_monotone hf (hd I))
  let H (I : RoundedIdeal B) := (ex I).choose
  have supH (I : RoundedIdeal B) :
      IsJoin (f '' {a : B | a.val ∈ I.val}) (H I) := (ex I).choose_spec
  have hm : Monotone H := by
    intro I J hij
    apply (supH I).2
    rintro _ ⟨a, ha, rfl⟩
    exact (supH J).1 ⟨a, hij ha, rfl⟩
  refine ⟨H, supH, (continuous_scott_iff roundedIdeal_dcpo hE H).2 ⟨hm, ?_⟩⟩
  intro D hD J hJ y hy
  obtain ⟨U, hu, hlu⟩ := roundedIdeal_union D hD
  have eq := (hJ.unique hlu)
  subst J
  apply le_antisymm
  · apply (supH U).2
    rintro _ ⟨a, ha, rfl⟩
    change a.val ∈ U.val at ha
    rw [hu] at ha
    obtain ⟨I, hi, hai⟩ := ha
    exact ((supH I).1 ⟨a, hai, rfl⟩).trans (hy.1 ⟨I, hi, rfl⟩)
  · apply hy.2
    rintro _ ⟨I, hi, rfl⟩
    exact hm (hlu.1 hi)

theorem roundedIdealExtension :
  ∀ {A : Type u} [PartialOrder A] {B : Set A}, IsDcpoBasis B →
    IsDcpo (RoundedIdeal B) ∧
    (∀ D : Set (RoundedIdeal B), Dir D →
      ∃ J : RoundedIdeal B, J.val = {a | ∃ I ∈ D, a ∈ I.val} ∧ IsJoin D J) ∧
    ∃ e : A ≃o RoundedIdeal B,
      (∀ x, (e x).val = basisBelow B x) ∧
      (∀ I, IsJoin I.val (e.symm I)) ∧
      ∀ {E : Type v} [PartialOrder E], IsDcpo E →
        ∀ f : B → E, Monotone f →
          let Ext := fun h : RoundedIdeal B → E =>
            @Continuous _ _ (Topology.scott (RoundedIdeal B) Set.univ)
              (Topology.scott E Set.univ) h ∧ ∀ b : B, h (e b.val) = f b
          ((∃ h, Ext h) ↔ ∀ b : B,
            IsJoin (f '' {a : B | a.val ∈ basisBelow B b.val}) (f b)) ∧
          ∀ h, Ext h →
            (∀ I : RoundedIdeal B, IsJoin (f '' {a : B | a.val ∈ I.val}) (h I)) ∧
            ∀ g, Ext g → g = h := by
  intro A _ B hB
  obtain ⟨e, he, hinv, hrec⟩ := roundedIdeal_reconstruction hB
  refine ⟨roundedIdeal_dcpo, roundedIdeal_union, e, he, hinv, ?_⟩
  intro E _ hE f hf Ext
  obtain ⟨H, supH, contH⟩ := roundedImageSup hB.1.1 hE f hf
  -- The directed presentation of I by basis ideals forces every extension.
  have forced (h : RoundedIdeal B → E) (hh : Ext h) (I : RoundedIdeal B) :
      h I = H I := by
    have images : h '' (e '' I.val) = f '' {a : B | a.val ∈ I.val} := by
      ext y
      constructor
      · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
        let b : B := ⟨a, I.property.1 ha⟩
        exact ⟨b, ha, (hh.2 b).symm⟩
      · rintro ⟨b, hb, rfl⟩
        exact ⟨e b.val, ⟨b.val, hb, rfl⟩, hh.2 b⟩
    apply ((continuous_scott_iff roundedIdeal_dcpo hE h).1 hh.1).2 _
      (hrec I).1 I (hrec I).2.1
    rw [images]
    exact supH I
  have atBasis (b : B) :
      IsJoin (f '' {a : B | a.val ∈ basisBelow B b.val}) (H (e b.val)) := by
    rw [← he b.val]
    exact supH _
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro ⟨h, hh⟩ b
    rw [← hh.2 b, forced h hh]
    exact atBasis b
  · intro cond
    exact ⟨H, contH, fun b => (atBasis b).unique (cond b)⟩
  · intro h hh
    refine ⟨fun I => ?_, fun g hg => funext fun I =>
      (forced g hg I).trans (forced h hh I).symm⟩
    rw [forced h hh]
    exact supH I

end JointFoundations.FND07
