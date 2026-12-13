import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaFlatLift
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaArtinSmooth
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaHensel
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaTorsorParam
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaFlatSpecial
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaFlatDeform

open AlgebraicGeometry CategoryTheory Limits IsLocalRing
open Specs.GeoVolumeTwo.EtaTorsorParam
open Specs.GeoVolumeTwo.EtaFlatDeform (Formal)
open GeoVolumeTwo.EtaTorsorParam

universe u
noncomputable section
namespace GeoVolumeTwo.EtaFlatLift
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

variable {R : Type u} [CommRing R]
  {C : Charts (.of R)} {Z : Over (P (.of R)).left}
  {M : Type u} [Group M] {e : ℤ} {r s : ℕ}
  {T U : SchemeOverRing R}

variable (S : Space C Z M e r s)
abbrev mat (w : T ⟶ S.W) := coeffPull (w ≫ S.k ≫ S.j ≫ S.p ≫ S.i).left S.matrix
abbrev ops (w : T ⟶ S.W) := restrict S.ops (w ≫ S.k ≫ S.j)

lemma valid (w : T ⟶ S.W) : Valid e (mat S w) (ops S w) := by
  refine ⟨(S.rankTest T _).mp ⟨w ≫ S.k ≫ S.j ≫ S.p, by simp⟩, ?_, ?_, ?_⟩
  · simpa only [Category.assoc] using S.valid T (w ≫ S.k ≫ S.j)
  · exact (S.laws T _).mp ⟨w ≫ S.k, by simp⟩
  · simpa only [Category.assoc] using (S.torsors T (w ≫ S.k)).mp ⟨w, rfl⟩

lemma mat_comp (f : U ⟶ T) (w : T ⟶ S.W) :
    mat S (f ≫ w) = coeffPull f.left (mat S w) := by
  unfold mat
  rw [Category.assoc, ← coeff_comp]
  rfl

lemma ops_comp (f : U ⟶ T) (w : T ⟶ S.W) :
    ops S (f ≫ w) = restrict (ops S w) f := by
  funext D t
  simp only [ops, restrict, Category.assoc]

lemma liftPoint (f : U ⟶ T) (w : U ⟶ S.W)
    (b : Coeff r s T.left) (c : Values C Z M r s T)
    (h : Valid e b c) (hb : coeffPull f.left b = mat S w) (hc : restrict c f = ops S w) :
    ∃ v : T ⟶ S.W, f ≫ v = w := by
  obtain ⟨v, ⟨h₁,h₂⟩, -⟩ := (classify S b c).mp h
  refine ⟨v, ((classify S _ _).mp (valid S w)).unique ?_ ⟨rfl,rfl⟩⟩
  change mat S v = b at h₁
  change ops S v = c at h₂
  change mat S (f ≫ v) = _ ∧ ops S (f ≫ v) = _
  rw [mat_comp, ops_comp, h₁, h₂, hb, hc]
  exact ⟨rfl,rfl⟩

lemma artin [IsLocalRing R] (h : Formal C Z M e r s) (p : FieldPoint S.W (ResidueField R)) :
    ArtinPointLifting p := by
  intro A B _ _ _ _ _ _ _ _ q hq hn _ _ a ha _
  let w : test R B ⟶ S.W := Over.homMk a ha
  obtain ⟨b,c,hv,hb,hc⟩ := h A B q hq hn _ _ (valid S w)
  obtain ⟨v,hv⟩ := liftPoint S (along q) w b c hv hb hc
  exact ⟨v.left, Over.w v, congrArg (fun z : test R B ⟶ S.W => z.left) hv⟩

section
variable [HenselianLocalRing R] [IsNoetherianRing R]

lemma liftData (h : Formal C Z M e r s)
    (a : Coeff r s (test R (ResidueField R)).left)
    (d : Values C Z M r s (test R (ResidueField R))) (hd : Valid e a d)
    (space : Space C Z M e r s) :
    ∃ (b : Coeff r s (base R).left) (c : Values C Z M r s (base R)),
      Valid e b c ∧ coeffPull (special R).left b = a ∧ restrict c (special R) = d := by
  obtain ⟨p,⟨hp,hdp⟩,-⟩ := (classify space a d).mp hd
  have : LocallyOfFiniteType space.W.hom := space.ft.1
  have sm := EtaArtinSmooth.criterion space.W p (artin space h p)
  obtain ⟨f,hf,hp'⟩ := EtaHensel.smoothSection R space.W.hom p.left (Over.w p)
    ((SchemeFoundations.SmoothEtaleLoci.memSmoothLocus _ _).mp sm)
  let w : base R ⟶ space.W := Over.homMk f hf
  have hw : special R ≫ w = p := Over.OverMorphism.ext hp'
  refine ⟨_,_,valid space w,?_,?_⟩
  · rw [← mat_comp, hw]
    exact hp
  · rw [← ops_comp, hw]
    exact hdp

end

/-- Lift a finite étale torsor of the closed fibre with its prescribed action.
Classification fixes the matrix and operations simultaneously, so the section
obtained from smoothness specializes to the original parameter. -/
theorem liftTorsor : Specs.GeoVolumeTwo.EtaFlatLift.liftTorsor.{u} := by
  intro R _ _ _ Z hf hflat hfp M _ _ Y a hY
  obtain ⟨C,e,r,s,b,d,hd,recover⟩ :=
    EtaFlatSpecial.presentationBridge R Z hf hflat hfp M Y a hY
  obtain ⟨space⟩ := EtaTorsorParam.parameter (.of R) C Z hf hflat hfp M e r s
  have h := EtaFlatDeform.infinitesimalBridge R C Z hf hflat hfp M e r s
  obtain ⟨b',d',hv,hb,hd'⟩ := liftData h b d hd space
  exact recover b' d' hv hb hd'

end GeoVolumeTwo.EtaFlatLift
