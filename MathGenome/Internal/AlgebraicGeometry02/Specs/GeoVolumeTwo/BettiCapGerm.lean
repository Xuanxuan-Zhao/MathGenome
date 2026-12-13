import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.BettiCap
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.BettiFundamental

noncomputable section
open CategoryTheory Topology Set P202Specs P202Specs.RelativeSingularChains
open P202Specs.LocalOrientation
namespace GeoVolumeTwo.Betti.Cap.Germ
open Fundamental

structure Chart (D : Data) {T : Type} [TopologicalSpace T] (F : Set T) where
  f : T → D.space
  emb : IsOpenEmbedding f
  support : ∀ y, y ∈ F ↔ f y ∈ D.left
  away : ∀ y, f y ∉ D.right

variable {T : Type} [TopologicalSpace T] {F : Set T} {D : Data}

def Chart.onF (A : Chart D F) (x : F) : D.left :=
  ⟨A.f x.val,(A.support _).mp x.property⟩

lemma Chart.onF_open (A : Chart D F) : IsOpenEmbedding A.onF := by
  apply IsOpenEmbedding.of_continuous_injective_isOpenMap
  · exact (A.emb.continuous.comp continuous_subtype_val).subtype_mk _
  · exact fun _ _ e => Subtype.ext (A.emb.injective (congrArg Subtype.val e))
  intro B hb
  obtain ⟨V,hV,rfl⟩ := isOpen_induced_iff.mp hb
  have eq : A.onF '' (Subtype.val ⁻¹' V) = Subtype.val ⁻¹' (A.f '' V) := by
    ext y
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact ⟨z.val,hz,rfl⟩
    · rintro ⟨z,hz,he⟩
      exact ⟨⟨z,(A.support _).mpr (he.symm ▸ y.property)⟩,hz,Subtype.ext he⟩
  rw [eq]
  exact (A.emb.isOpenMap _ hV).preimage continuous_subtype_val

def Chart.back (A : Chart D F) : (⟨TopCat.of T,Fᶜ⟩ : Pair) ⟶ co D :=
  ⟨TopCat.ofHom ⟨A.f,A.emb.continuous⟩,fun y h k => h ((A.support y).mpr k)⟩

def locality : Prop :=
  ∀ (M : Mixed.{0}) (c : Operation), formula M c →
  ∀ (D E : Data) (h : Good D) (k : Good E)
    (T : Type) [TopologicalSpace T] (F : Set T) (A : Chart D F) (B : Chart E F)
    (x : F) (p : ℕ) (j : ℤ) (a : HC (co D) p) (b : HC (co E) p)
    (z : H D.rightPair j) (v : H E.rightPair j) (w : H (localPair T x.val) j),
    pull A.back p a = pull B.back p b →
    push (localMap A.f A.emb x.val) j w = push (point D.rightPair _ (A.away x.val)) j z →
    push (localMap B.f B.emb x.val) j w = push (point E.rightPair _ (B.away x.val)) j v →
    ∃ u : H (localPair F x) (j-p),
      push (localMap A.onF A.onF_open x) (j-p) u =
        push (point (out D) (A.onF x) (A.away x.val)) (j-p) (c D h p j a z) ∧
      push (localMap B.onF B.onF_open x) (j-p) u =
        push (point (out E) (B.onF x) (B.away x.val)) (j-p) (c E k p j b v)

end GeoVolumeTwo.Betti.Cap.Germ
