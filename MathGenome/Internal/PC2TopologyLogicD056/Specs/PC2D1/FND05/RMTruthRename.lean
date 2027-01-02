import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.RMSyntax

namespace PC2D1.FND05.RMTruthRename
open PC2D1.FND04 TwoSort RM RMModelData
open Arithmetic (zero)
local notation "Z" => (zero : Tm)
local infixr:35 " ⋏ " => both
local infixr:32 " ⋎ " => either
local infixr:28 " ⟹ " => entails
local infix:50 " ≐ " => eq

def slots (k b d x y : Tm) := below x k ⋏ reads b d x y

def opened (k i b d s x y : Tm) :=
  (x ≐ i ⋏ y ≐ s) ⋎ (no (x ≐ i) ⋏ slots k b d x y)

def renameP (L : Nat) (f : Tm → Tm → Pred) (a u : Tm) :=
  trace (fun prev q =>
    syntaxStep L (fun _ => no (Z ≐ Z)) none prev q ⋎
    someNum fun stack => someNum fun x => someNum fun y => someNum fun n =>
      q ≐ node one stack (variableCode x) (variableCode y) n ⋏
      f x y ⋏ matchVar true stack x y) (node Z Z a u Z)

def compatible (f g : Tm → Tm → Pred) (X Y : Tm) :=
  every fun x => every fun p => every fun q =>
    f x p ⋏ g x q ⟹ (p ≐ X ⋏ q ≐ Y) ⋎ (no (p ≐ X) ⋏ q ≐ p)

def comparison (L : Nat) (f g : Tm → Tm → Pred) (X Y a u z : Tm) :=
  renameP L f a u ⋏ renameP L g a z ⋏ compatible f g X Y ⟹
    inst L X (variableCode Y) u z

def Expected.compareRename : Prop := ∀ L : Nat, Derives RCA0 ((languageP L ⟹
  every fun k => every fun b => every fun d =>
  every fun m => every fun c => every fun e =>
  every fun X => every fun Y => every fun a => every fun u => every fun z =>
    comparison L (slots k b d) (slots m c e) X Y a u z ⋏
    every fun i => every fun s =>
      comparison L (opened k i b d s) (slots m c e) X Y a u z) 0)

end PC2D1.FND05.RMTruthRename
