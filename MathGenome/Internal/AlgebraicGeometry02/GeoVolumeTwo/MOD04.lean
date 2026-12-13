import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MOD04
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.PicJac
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.AbelLines

open AlgebraicGeometry CategoryTheory
open GeoVolumeTwo.Rigid Specs.GeoVolumeTwo.AbelLines

universe u
namespace GeoVolumeTwo.MOD04
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

theorem rigidifiedPicard : Specs.GeoVolumeTwo.MOD04.rigidifiedPicard.{u} := by
  intro k _ _ X hx e
  obtain ⟨P,G,R,mul,sep,strata,J,GJ,j,mon,hj,conn,comp,av,_⟩ :=
    PicJac.jacobian hx e
  refine ⟨P,G,R,mul,fun _ f => PicFunctor.classify_eq_pull R f,sep,strata,
    ⟨J,GJ,j,mon,hj,conn,comp,av,hj.2.2.2.1⟩,LineMaps.cartier,?_⟩
  intro d large S i hi
  have deg := (hi.2.2.2.2 S i).mpr ⟨𝟙 S, Category.id_comp i⟩
  obtain ⟨model,lines,empty⟩ := AbelLines.bundle hx R LineMaps.cartier d large i deg
  rw [PicFunctor.classify_eq_pull] at deg
  let A := pullPair i R.universal
  obtain ⟨rank,change⟩ := AbelLines.sections hx A d large deg
  refine ⟨rank,change,model,lines,?_,empty⟩
  intro Q D
  rw [R.natural, PicFunctor.classify_eq_pull,
    (PicFunctor.onPairs (arrow (S := S) Q) A A).1]
  exact D.property.symm

end GeoVolumeTwo.MOD04
