import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaBundleMatrix
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaLineTwists
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaLineSections
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaLineDiagonal
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaLineFrameLift

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
open Specs.SchemeFoundations.RepresentableProjectivePoints
open SchemeFoundations.LineBundleSpecs (tensorSection)
universe u
noncomputable section
namespace GeoVolumeTwo.EtaBundleMatrix
set_option backward.isDefEq.respectTransparency false

variable {A : CommRingCat.{u}} {X : Scheme.{u}} {r s : ℕ}
  {p : X ⟶ Spec A} {q : Tuple X 1} {H G : X.Modules}

/-- Expand the two coordinate products in the quotient basis. -/
theorem diagonalExistsUnique (e : tensor H q.line.val ≅ G)
    {v : Fin r → Γ(G, ⊤)} (hv : Frame p v) (w : Fin s → Γ(H, ⊤)) :
    ∃! M : Pencil A r s, Diagonal p q e v w M := by
  let a := fun (j : Fin s) (k : Fin 2) =>
    e.hom.app ⊤ (tensorSection H q.line.val ⊤ (w j) (q.sectionAt k))
  choose b hb using fun j => hv.2 (a j 1)
  choose c hc using fun j => hv.2 (-a j 0)
  refine ⟨fun i j k => if k = 0 then b j i else c j i, ?_, ?_⟩
  · intro j
    simp only [show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]
    exact ⟨hb j, hc j⟩
  · intro N hN
    funext i j k
    fin_cases k
    · exact congrFun (hv.1 ((hN j).1.trans (hb j).symm)) i
    · exact congrFun (hv.1 ((hN j).2.trans (hc j).symm)) i

theorem presentationOfExact (hg : HasFrames p G) (hh : HasFrames p H)
    (he : Nonempty (tensor H q.line.val ≅ G))
    (hex : ∀ (e : tensor H q.line.val ≅ G) {r s : ℕ}
      (v : Fin r → Γ(G, ⊤)) (w : Fin s → Γ(H, ⊤)) (M : Pencil A r s),
      UniversalFrame p v → UniversalFrame p w → Diagonal p q e v w M → Presents p q v M) :
    PresentationResult p q H G := by
  refine ⟨hg, hh, he, ?_⟩
  intro e r s v w hv hw
  obtain ⟨M, hM, _⟩ := diagonalExistsUnique e hv w
  exact ⟨M, hM, hex e v w M (hg.2 v hv) (hh.2 w hw) hM⟩

theorem consecutiveVanishing {S : Scheme.{u}} [IsAffine S] [IsNoetherian S]
    [CompactSpace X] (f : X ⟶ S) (hf : ClassicallyProjective f)
    (L : LineBundle X) (hl : IsAmple L) (E : X.Modules) (hE : IsCoherent E) :
    ∃ N : ℕ, ∀ n ≥ N,
      let U := tensor E (intPower L.val (.ofNat n))
      let V := tensor E (intPower L.val (.ofNat (n+1)))
      Nonempty (tensor U L.val ≅ V) ∧
      ∀ i : ℕ, 0 < i → IsZero ((cohomology ⊤ i).obj U) ∧ IsZero ((cohomology ⊤ i).obj V) := by
  obtain ⟨N, hN⟩ := Serre.eventual f hf L hl E hE
  refine ⟨N, fun n hn => ⟨⟨SchemeFoundations.LineBundles.tensorAssociator E
    (intPower L.val (.ofNat n)) L.val⟩, ?_⟩⟩
  exact fun i hi => ⟨(hN n hn).2 i hi, (hN (n+1) (Nat.le.step hn)).2 i hi⟩

/-- A basis exists over the local Artin ring, and every choice of basis
pulls back to a basis along each base extension. -/
theorem framesOfSpecialZero [IsArtinianRing A] [IsLocalRing A]
    {F : (line A).left.Modules} (hF : IsFiniteLocallyFree F)
    (hz : SpecialZero (line A).hom F) : HasFrames (line A).hom F := by
  obtain ⟨hex, hbase⟩ := EtaLineSections.sections A F hF hz
  exact ⟨hex, fun v hv => ⟨hv, fun T => (hbase T).2 v hv⟩⟩

/-- The same two ordered bases give both the signed diagonal coefficients
and the split exact presentation on the standard affines. -/
theorem artinPresentation : Specs.GeoVolumeTwo.EtaBundleMatrix.artinPresentation.{u} := by
  intro A _ _ q hq H G hH hG he hzH hzG
  refine presentationOfExact (framesOfSpecialZero hG hzG) (framesOfSpecialZero hH hzH) he ?_
  intro e r s v w M hv hw hm
  exact EtaLineDiagonal.chartExact A q hq H G hH hG hzH hzG e v w M hv hw hm

/-- Use the bound for the smaller twist n = e - 1. Over a field, degree-one
vanishing transfers to the closed fibre for each of the two twists. -/
theorem fieldPresentation : Specs.GeoVolumeTwo.EtaBundleMatrix.fieldPresentation.{u} := by
  intro K _ q hq E hE
  obtain ⟨C, hu, hc⟩ := hq
  obtain ⟨hcompact, hp, ha, hbundles⟩ := EtaLineTwists.geometry K C q hu hc
  obtain ⟨hcoh, htwist⟩ := hbundles E hE
  obtain ⟨N, hN⟩ := consecutiveVanishing (line (CommRingCat.of K)).hom hp q.line ha E hcoh
  refine ⟨N, ?_⟩
  intro n hn H G
  obtain ⟨he, hz⟩ := hN n hn
  obtain ⟨hzH, hzG⟩ := hz 1 Nat.one_pos
  exact ⟨hz, artinPresentation (CommRingCat.of K) q ⟨C, hu, hc⟩ H G
    (htwist n) (htwist (n+1)) he
    (EtaLineTwists.specialZero K H (htwist n) hzH)
    (EtaLineTwists.specialZero K G (htwist (n+1)) hzG)⟩

/-- The specified quotient identification and the ordered columns both
survive reduction, even when the input matrix was chosen independently. -/
theorem liftPresentation : Specs.GeoVolumeTwo.EtaBundleMatrix.liftPresentation.{u} :=
  EtaLineFrameLift.liftPresentation

end GeoVolumeTwo.EtaBundleMatrix
