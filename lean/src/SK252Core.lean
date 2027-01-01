import SK251End
import SK244End
import SK226Eval

namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.Skeleton.Depths Erdos366.Skeleton.Calibration
open Global366 Global366.SlotEnergy
open Erdos366.LeafScale
attribute [local instance] Erdos366.Columns.library_profiles
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 8200

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)


open PowerPrice
open scoped Matrix.Norms.L2Operator
variable {F X : Type} [Field F] {ι : Fin 2 → Type}
local notation "ν₀" => Var X ι

def amp252 (C : Fin 2 → ℝ) (z : Option ν₀ → ℂ) (i : Fin 2) (k : ι i) : ℂ :=
  (Real.exp (-C i) : ℂ) * z (some (.inl ⟨i,k⟩))

def vector252 (R : Rig F X ι) (C : Fin 2 → ℝ) (τ : F →+* ℂ) (z : Option ν₀ → ℂ)
    (x : X) (i : Fin 2) (k : ι i) : ℂ :=
  amp252 C z i k * τ (R.coeff i k x)

def pairPoly252 (a : ι 0) (b : ι 1) (c : F) : Matrix (Fin 2) (Fin 2) (MvPolynomial ν₀ F) :=
  let p : MvPolynomial ν₀ F := MvPolynomial.C c *
    MvPolynomial.X (.inl ⟨0,a⟩) * MvPolynomial.X (.inl ⟨1,b⟩)
  !![0,p;p,0]

def center252 (a : ι 0) (b : ι 1) (c : F) (C : Fin 2 → ℝ) (τ : F →+* ℂ)
    (z : Option ν₀ → ℂ) : ℂ :=
  (1-z none) * τ c * amp252 C z 0 a * amp252 C z 1 b

def twist252 (τ : F →+* ℂ) (z : Option ν₀ → ℂ) (e : ν₀ → Bool) (o : Option ν₀) : ℂ :=
  τ (lift209 (sign226 F e) o) * z o

def block252 (a : ι 0) (b : ι 1) (c : F) (τ : F →+* ℂ) (z : Option ν₀ → ℂ)
    (e : ν₀ → Bool) : Matrix (Fin 2) (Fin 2) ℂ :=
  (1-z none) • (pairPoly252 (X := X) a b c).map
    (MvPolynomial.eval₂Hom τ (twist252 τ z e ∘ some))

def flip252 (a : ι 0) (b : ι 1) (w : ℂ) (e : ν₀ → Bool) : ℂ :=
  if e (.inl ⟨0,a⟩) then -(if e (.inl ⟨1,b⟩) then -w else w)
  else if e (.inl ⟨1,b⟩) then -w else w

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.amp252
#print axioms Erdos366.Skeleton.Neutral.vector252
#print axioms Erdos366.Skeleton.Neutral.pairPoly252
#print axioms Erdos366.Skeleton.Neutral.center252
#print axioms Erdos366.Skeleton.Neutral.twist252
#print axioms Erdos366.Skeleton.Neutral.block252
#print axioms Erdos366.Skeleton.Neutral.flip252
