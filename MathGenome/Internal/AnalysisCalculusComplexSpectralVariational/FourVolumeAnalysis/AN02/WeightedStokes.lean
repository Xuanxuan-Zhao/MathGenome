import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN02.WeightedStokes
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN02.FaceExpansion
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN02.FaceMatch

noncomputable section
namespace FourVolumeAnalysis.AN02.WeightedStokes
open Specs.D04.C01.EuclideanInterfaces.Model
open Specs.D04.C13.NormalizedFormsAndWedge.Model
open Specs.FourVolumeAnalysis.AN02.PieceFaces.Model
open Specs.FourVolumeAnalysis.AN02.WeightedStokes

theorem piece_expansion {d n : ℕ} {O : Set (E n)} (P : Piece d O)
    (ω : FormField n d) (h : IsCrForm (some 1) O ω) :
    HasBulkIntegral P ω (∑ t, faceIntegral (P.face t) ω) := by
  obtain ⟨body, m, F, hi⟩ := P
  cases body with
  | inl c => exact FaceExpansion.cell_expansion c F hi ω h
  | inr M => exact FaceExpansion.manifold_expansion M F hi ω h

theorem weighted : weightedType := by
  intro d n A B D ω h
  let I := fun j => ∑ t, faceIntegral ((A.piece j).face t) ω
  let f := fun i : Occurrence A => weightAt A i * faceIntegral (faceAt A i) ω
  have expand : (∑ j, A.weight j * I j) = ∑ i, f i := by
    rw [Fintype.sum_sigma]
    apply Finset.sum_congr rfl
    intro j _
    unfold I
    rw [Finset.mul_sum]
    rfl
  have cancel : ∀ i : Fin D.pairs, (∑ b : Bool, f (D.index (.inr (i,b)))) = 0 := by
    intro i
    obtain ⟨hw, hd⟩ := D.internal i
    have hc := FaceMatch.face_cancel hd ω h
    rw [Fintype.sum_bool, add_comm]
    unfold f
    rw [hw, ← mul_add]
    exact mul_eq_zero_of_right _ hc
  have outer : (∑ j, A.weight j * I j) = ∑ t : Fin B.count, f (D.index (.inl t)) := by
    rw [expand, ← D.index.sum_comp f, Fintype.sum_sum_type, Fintype.sum_prod_type]
    simp only [cancel, Finset.sum_const_zero, add_zero]
  refine ⟨I, fun j => piece_expansion (A.piece j) ω h, outer, outer.trans ?_⟩
  apply Finset.sum_congr rfl
  intro t _
  obtain ⟨hw, hd⟩ := D.external t
  have he := FaceMatch.directed_integral hd ω h
  rw [one_mul] at he
  unfold f
  rw [hw]
  exact congrArg (B.weight t * ·) he

theorem unweighted : unweightedType := by
  intro d n A B D ha ω h
  obtain ⟨I, hi, hu, hb⟩ := weighted D ω h
  have hw (t : Fin B.count) : B.weight t = 1 :=
    (D.external t).1.symm.trans (ha _)
  exact ⟨I, hi, by simpa only [weightAt, ha, one_mul] using hu,
    by simpa only [hw, ha, one_mul] using hb⟩

end FourVolumeAnalysis.AN02.WeightedStokes
