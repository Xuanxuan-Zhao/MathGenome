import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Cones
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_C02_02

namespace JointGeometry.GEO13

abbrev RealSpectrum := Specs.JointGeometry.GEO13.RealSpectrum

namespace RealSpectrum

universe u v
variable {A : Type u} [CommRing A] {B : Type v} [CommRing B]

abbrev harrisonOpen := @Specs.JointGeometry.GEO13.RealSpectrum.harrisonOpen

instance harrisonTopology (A : Type u) [CommRing A] : TopologicalSpace (RealSpectrum A) :=
  Specs.JointGeometry.GEO13.RealSpectrum.harrisonTopology A

abbrev comap := @Specs.JointGeometry.GEO13.RealSpectrum.comap

theorem isOpen_harrisonOpen (a : A) : IsOpen (harrisonOpen a) :=
  TopologicalSpace.isOpen_generateFrom_of_mem ⟨a, rfl⟩

theorem mem_closure_singleton_iff (P Q : RealSpectrum A) :
    Q ∈ closure ({P} : Set (RealSpectrum A)) ↔ P.val ⊆ Q.val := by
  rw [← specializes_iff_mem_closure, specializes_iff_forall_open]
  constructor
  · intro h a ha
    by_contra hQa
    have hQ : Q ∈ harrisonOpen (-a) :=
      ⟨(Q.property.2.1 a).resolve_left hQa, by simpa only [neg_neg] using hQa⟩
    have hP := h _ (isOpen_harrisonOpen (-a)) hQ
    exact hP.2 (by simpa only [neg_neg] using ha)
  · intro h s hs
    change TopologicalSpace.GenerateOpen (Set.range (harrisonOpen (A := A))) s at hs
    induction hs with
    | basic s hs =>
        obtain ⟨a, rfl⟩ := hs
        intro hQ
        have hn : -a ∉ P.val := fun ha => hQ.2 (h ha)
        exact ⟨(P.property.2.1 a).resolve_right hn, hn⟩
    | univ => intro _; exact Set.mem_univ _
    | inter _ _ _ _ ih₁ ih₂ => exact fun hs => ⟨ih₁ hs.1, ih₂ hs.2⟩
    | sUnion _ _ ih =>
        rintro ⟨t, ht, hQt⟩
        exact ⟨t, ht, ih t ht hQt⟩

theorem eq_of_specialization_of_support_eq (P Q : RealSpectrum A)
    (h : Q ∈ closure ({P} : Set (RealSpectrum A)))
    (hs : coneSupport P.val = coneSupport Q.val) : P = Q := by
  have hPQ := (mem_closure_singleton_iff P Q).mp h
  apply Subtype.ext
  refine Set.Subset.antisymm hPQ ?_
  intro a ha
  rcases P.property.2.1 a with hp | hn
  · exact hp
  · have hQa : a ∈ coneSupport Q.val := ⟨ha, hPQ hn⟩
    have hPa : a ∈ coneSupport P.val := hs.symm ▸ hQa
    exact hPa.1

theorem preimage_harrisonOpen (f : A →+* B) (a : A) :
    comap f ⁻¹' harrisonOpen a = harrisonOpen (f a) := by
  ext P
  change (f a ∈ P.val ∧ f (-a) ∉ P.val) ↔ (f a ∈ P.val ∧ -f a ∉ P.val)
  rw [map_neg]

theorem continuous_comap (f : A →+* B) : Continuous (comap f) := by
  apply continuous_generateFrom_iff.mpr
  rintro _ ⟨a, rfl⟩
  rw [preimage_harrisonOpen]
  exact isOpen_harrisonOpen (f a)

end RealSpectrum
end JointGeometry.GEO13
