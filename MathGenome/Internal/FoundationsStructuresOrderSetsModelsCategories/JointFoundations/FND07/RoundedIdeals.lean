import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND07.Interpolation
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND07.RoundedIdeals

universe u
namespace JointFoundations.FND07

abbrev IsRoundedIdeal {P : Type u} [PartialOrder P] : Set P → Set P → Prop :=
  Specs.JointFoundations.FND07.IsRoundedIdeal (P := P)

abbrev RoundedIdeal {P : Type u} [PartialOrder P] : Set P → Type u :=
  Specs.JointFoundations.FND07.RoundedIdeal (P := P)

variable {P : Type u} [PartialOrder P] {B : Set P}

theorem roundedIdeal_union (D : Set (RoundedIdeal B)) (hD : Dir D) :
    ∃ J : RoundedIdeal B, J.val = {a | ∃ I ∈ D, a ∈ I.val} ∧ IsJoin D J := by
  let U := {a | ∃ I ∈ D, a ∈ I.val}
  have hu : IsRoundedIdeal B U := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro a ⟨I, _, ha⟩
      exact I.property.1 ha
    · obtain ⟨I, hi⟩ := hD.1
      obtain ⟨a, ha⟩ := I.property.2.1
      exact ⟨a, I, hi, ha⟩
    · rintro a ha b ⟨I, hi, hb⟩ hab
      exact ⟨I, hi, I.property.2.2.1 a ha b hb hab⟩
    · rintro a ⟨I, hi, ha⟩ b ⟨J, hj, hb⟩
      obtain ⟨K, hk, hik, hjk⟩ := hD.2 I hi J hj
      obtain ⟨c, hc, hac, hbc⟩ :=
        K.property.2.2.2 a (hik ha) b (hjk hb)
      exact ⟨c, ⟨K, hk, hc⟩, hac, hbc⟩
  refine ⟨⟨U, hu⟩, rfl, ?_, ?_⟩
  · intro I hi a ha
    exact ⟨I, hi, ha⟩
  · rintro K hk a ⟨I, hi, ha⟩
    exact hk hi ha

theorem roundedIdeal_dcpo : IsDcpo (RoundedIdeal B) := by
  intro D hd
  obtain ⟨J, _, hj⟩ := roundedIdeal_union D hd
  exact ⟨J, hj⟩

theorem roundedIdeal_dir (hP : IsDcpo P) (I : RoundedIdeal B) : Dir I.val := by
  refine ⟨I.property.2.1, ?_⟩
  intro a ha b hb
  obtain ⟨c, hc, hac, hbc⟩ := I.property.2.2.2 a ha b hb
  exact ⟨c, hc, le_of_wayBelow hP hac, le_of_wayBelow hP hbc⟩

theorem basisBelow_rounded (hB : IsDcpoBasis B) (x : P) :
    IsRoundedIdeal B (basisBelow B x) := by
  refine ⟨fun _ h => h.1, (hB.2 x).1.1, ?_, ?_⟩
  · intro a ha b hb hab
    exact ⟨ha, wayBelow_mono hB.1.1 le_rfl hab ((hB.2 x).2.1 hb)⟩
  · intro a ha b hb
    let f : Bool → P := fun i => if i then a else b
    have hf : ∀ i, WayBelow (f i) x := by
      intro i
      cases i
      · exact hb.2
      · exact ha.2
    obtain ⟨c, hc, h⟩ := basisBelow_interpolate_finite hB f hf
    exact ⟨c, hc, h true, h false⟩

theorem roundedIdeal_reconstruction (hB : IsDcpoBasis B) :
    ∃ e : P ≃o RoundedIdeal B,
      (∀ x, (e x).val = basisBelow B x) ∧
      (∀ I, IsJoin I.val (e.symm I)) ∧
      ∀ I : RoundedIdeal B, Dir (e '' I.val) ∧ IsJoin (e '' I.val) I ∧
        I.val = {a | ∃ b ∈ I.val, a ∈ basisBelow B b} := by
  let F (x : P) : RoundedIdeal B := ⟨basisBelow B x, basisBelow_rounded hB x⟩
  have ex (I : RoundedIdeal B) := hB.1.1 I.val (roundedIdeal_dir hB.1.1 I)
  let G (I : RoundedIdeal B) := (ex I).choose
  have supG (I : RoundedIdeal B) : IsJoin I.val (G I) := (ex I).choose_spec
  have left : Function.LeftInverse G F := fun x => (supG (F x)).unique (hB.2 x).2
  have right : Function.RightInverse G F := by
    intro I
    apply Subtype.ext
    apply Set.Subset.antisymm
    · intro a ha
      obtain ⟨y, hay, hy⟩ := wayBelow_interpolate hB.1 (x := G I) (a := a) ha.2
      obtain ⟨c, hc, hyc⟩ := hy I.val (roundedIdeal_dir hB.1.1 I) _ (supG I) le_rfl
      exact I.property.2.2.1 a ha.1 c hc (wayBelow_mono hB.1.1 le_rfl hay hyc)
    · intro a ha
      obtain ⟨c, hc, hac, _⟩ := I.property.2.2.2 a ha a ha
      exact ⟨I.property.1 ha, wayBelow_mono hB.1.1 le_rfl hac ((supG I).1 hc)⟩
  have monoF : Monotone F := by
    intro x y hxy a ha
    exact ⟨ha.1, wayBelow_mono hB.1.1 le_rfl ha.2 hxy⟩
  let e : P ≃o RoundedIdeal B :=
    { toEquiv := ⟨F, G, left, right⟩
      map_rel_iff' := by
        intro x y
        change F x ≤ F y ↔ x ≤ y
        exact ⟨fun h => (hB.2 x).2.2 fun _ ha => (hB.2 y).2.1 (h ha),
          fun h => monoF h⟩ }
  refine ⟨e, fun _ => rfl, supG, ?_⟩
  intro I
  have hd := roundedIdeal_dir hB.1.1 I
  have de : Dir (e '' I.val) := by
    refine ⟨hd.1.image e, ?_⟩
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    obtain ⟨c, hc, hac, hbc⟩ := hd.2 a ha b hb
    exact ⟨e c, ⟨c, hc, rfl⟩, e.monotone hac, e.monotone hbc⟩
  have eq : I.val = {a | ∃ b ∈ I.val, a ∈ basisBelow B b} := by
    ext a
    constructor
    · intro ha
      obtain ⟨b, hb, hab, _⟩ := I.property.2.2.2 a ha a ha
      exact ⟨b, hb, I.property.1 ha, hab⟩
    · rintro ⟨b, hb, ha, hab⟩
      exact I.property.2.2.1 a ha b hb hab
  refine ⟨de, ?_, eq⟩
  obtain ⟨J, hJ, hj⟩ := roundedIdeal_union _ de
  have hji : J = I := by
    apply Subtype.ext
    refine hJ.trans (Eq.trans ?_ eq.symm)
    ext a
    constructor
    · rintro ⟨_, ⟨b, hb, rfl⟩, ha⟩
      exact ⟨b, hb, ha⟩
    · rintro ⟨b, hb, ha⟩
      exact ⟨e b, ⟨b, hb, rfl⟩, ha⟩
  exact hji ▸ hj

end JointFoundations.FND07
